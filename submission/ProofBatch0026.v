From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0002 ProofBatch0001 ProofBatch0005 ProofBatch0025 ProofBatch0022 ProofBatch0021 ProofBatch0007 ProofBatch0008 ProofBatch0006 ProofBatch0010 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require Parameters SourceSemantics.

Module Qz340.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Lemma occupancy_link {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
memory t root=memory s root.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Lemma advance_cursor_link {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> memory t root=memory s root.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Eq by lia;lia.
Qed.

Lemma last_cursor_link {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> exists prev,memory s root=Word prev /\ has_word t top_key prev.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test) as (Prev & _).
exists prev;auto.
Qed.
End Qz340.

Module Qz341.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Import Qzb0.
Import Qz33c Qz33b.
Import Qz340 Qz33f Qzb2 Qz33d.
Definition cursor_link {F} (s t:state 64 F) root slot :=
if slot <? 15 then has_word t top_key root /\ memory t root=memory s root
else exists prev,memory s root=Word prev /\ has_word t top_key prev.
Lemma branch_updates_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_link u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(Base:memory v root=memory s root) by(rewrite Middle;apply High;exact(proj1(proj2 Chain))).
unfold cursor_link;destruct(N.ltb_spec slot 15) as [Small|Last].
- split;[exact(proj1(advance_witness_state v t root (w2n sp) hi slot fs 0 Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor))|].
rewrite <-Base;exact(advance_cursor_link v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor).
- assert(slot=15) by lia;subst slot.
destruct(last_cursor_link v t hp fp sp hi br root fs ltac:(eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]])
ltac:(unfold arena_pointers;rewrite Gv,G;exact P) O (Keep _ _ Top) (Keep _ _ Idx) (Keep _ _ Br) (Keep _ _ Md) Room Cap Cv Cursor) as (prev & Link & Top').
exists prev;rewrite <-Base;auto.
Qed.
Lemma resume_branch_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

pose proof(branch_updates_link entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates) as End.
unfold cursor_link in *;destruct(slot <? 15).
- destruct End as [Top' Same];split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]|exact Same].
- destruct End as (prev & Link & Top');exists prev;split;[exact Link|apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]].

Qed.

Theorem branch_iteration_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_link z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
assert(Base:memory z root=memory s root) by(apply Above;exact(proj1(proj2 Chain))).
unfold cursor_link in *;destruct(slot <? 15).
- destruct Resume as [Top' Same];split;[apply leave_word;[discriminate|exact Top']|change(memory u root=memory s root);rewrite Same;exact Base].
- destruct Resume as (prev & Link & Top');exists prev;split;[rewrite <-Base;exact Link|apply leave_word;[discriminate|exact Top']].
Qed.
End Qz341.

Module Qz342.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Import Qzb0.
Import Qz33c Qz33b.
Import Qz341 Qz33f Qzb2.
Theorem extension_iteration_link {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists prev,memory s root=Word prev /\ has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

destruct Chain as (_ & Low & Hi & _ & old & Link & Ch).
assert (Saved:memory z root=Word old) by (rewrite Above by exact Low;exact Link).
destruct (extension_resume_footprint z u hp fp sp root old (mapped_preserved _ _ _ _ Update M) Pz O Tz Saved Low Run) as (Tu & H).
exists old;split;[exact Link|split;[apply leave_word;[discriminate|exact Tu]|]].
intros a At;change(memory u a=memory s a);rewrite H by exact At;apply Above,At.
Qed.
End Qz342.

Module Qz343.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.






(** Prefixes stop at the next guard and include only completed loop bodies. *)
Inductive witness_prefix {F} (start:state 64 F) : state 64 F -> Prop :=
| prefix_start : witness_prefix start start
| prefix_iteration s t v : witness_prefix start s -> eval s (fst witness_loop)=Some(ValWord v) ->
v<>n2w 0 -> clock s<>0 -> evaluate(snd witness_loop,dec_clock s)=(None,t) -> witness_prefix start t.










Import Qz61.
End Qz343.

Module Qz344.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz5e Qz26 Qz2 Qz5f Qz16 Qz20.
Import SourceSemantics.
Import alignment.
Import Qz9c Qz64.
Import Qz9d Qz9f Qza1 Qz9e.
Import Parameters.
Import Qza2.
Definition old_heap_words {F} (s t:state 64 F) (hp:word 64):=
forall a,w2n a+8<=w2n hp -> memory t a=memory s a.
Theorem compact_old_heap {F} (s t:state 64 F) hp fp sp p n val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn_compact_to_nibbles body] in E.
apply after_mpt_guard in E;[|exact (proj1 M)].
Ltac heap_decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (name & u & V & B & ->);clear E;rename B into E.
heap_decl E byte0 Byte;heap_decl E first_nibble First;heap_decl E leaf Leaf.
destruct (op_returns_word _ _ _ _ Leaf) as (flag & ->).
heap_decl E odd Odd;match type of E with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (Words:has_word start (strlit "p") p /\ has_word start (strlit "n") n /\ has_word start (strlit "is_leaf") flag).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (Ps & Ns & Fl).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn [extra.OPT_MMAP eval] in Size;rewrite Ns in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 M);rewrite C in L.
destruct (alloc_array_call (n2w 2*n)%w b ls rt (dec_clock start) allocated hp fp sp base C Ptr O L Run) as (-> & Room & Pt & Ot & Mem).
heap_decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "out") hp /\ has_word entry (strlit "k") (n2w 0) /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\ has_word entry (strlit "is_leaf") flag).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as (D & K & Pe & Ne & Fe).
destruct (seq_return_after _ _ _ _ _ (compact_prefix_no_return _ _) Init) as (u & Write & Tail).
destruct (compact_first_byte _ _ entry u hp D K Write) as (k & Max & Ku & Loc & G & High).
assert (Kept:forall key w,key<>strlit "k" -> has_word entry key w -> has_word u key w)
by (intros key w Dif V;unfold has_word;rewrite Loc by exact Dif;exact V).
pose proof (Kept (strlit "p") p ltac:(discriminate) Pe) as Pu.
pose proof (Kept (strlit "n") n ltac:(discriminate) Ne) as Nu.
pose proof (Kept (strlit "out") hp ltac:(discriminate) D) as Du.
pose proof (Kept (strlit "is_leaf") flag ltac:(discriminate) Fe) as Fu.
destruct (call_then_return _ _ _ u _ _ Tail) as (vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite (proj1 WORD_ADD_0) in Look.
assert (Mu:mapped u) by (eapply mapped_preserved;[exact Write|exact (mapped_preserved _ _ _ _ Run M)]).
rewrite (proj1 Mu) in Look.
pose proof (compact_allocation_nonwrapping (ValWord(p+n2w 1)%w) n (ValWord(hp+n2w k)%w) pc ls2 sh (dec_clock u) done0 result0 Mu Look Convert) as (NZ & Fits & Width).
rewrite Width in Room.
assert (Sub:w2n(n-n2w 1)%w=w2n n-1) by (rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n n);lia);reflexivity).
assert (Plus:w2n(hp+n2w k)%w=w2n hp+k) by (apply frame_slot_offset;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct (expand_range _ _ _ _ _ _ (dec_clock u) done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia) Convert) as (Gt & Mt).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP set_locals locals] in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn [option.OPTION_BIND] in Ret;repeat rewrite (proj1 WORD_ADD_0) in Ret.
match type of Ret with context [if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
intros a Before;change(memory done0 a=memory s a).
rewrite Mt by(left;rewrite Plus;lia).
change(memory u a=memory s a);rewrite High by(left;exact Before).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary compact_call_old_heap {F} p n pc ls sh (s t:state 64 F) hp fp sp val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> old_heap_words s t hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "compact_to_nibbles")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_compact_to_nibbles,Comb [One;One;One])))
by (vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply compact_old_heap in E;[exact E|exact M|exact P|exact O| |];
match goal with |- has_word _ ?key ?word => change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord word)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz344.

Module Qz345.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz9e Qz4f Qz99.
Import Parameters.
Import Qz9f Qz9a.
Import Qza3 Qza1 Qza5 Qz4e Qz68 Qza8 Qz93.
Import Qza4 Qza6 Qz344 Qz8c Qza2 Qz4a Qz51 Qz50.
Lemma scratch_record_heap {F} key (s t:state 64 F) hp fp sp out (property:state 64 F->word 64->Prop) :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
(forall (z u:state 64 F) q,let entry:=set_var key (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init key,entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ property u q /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros C Ptr Ord Ready E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct (guest_witness_allocation _ _ _ (dec_clock s) z v C L Run) as (sp0 & fp0 & q & S & Fp & Floor & Room & -> & Mem & G).
change (FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0)) in S;rewrite (proj2 (proj2 Ptr)) in S;injection S as <-.
change (FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0)) in Fp;rewrite (proj1 (proj2 Ptr)) in Fp;injection Fp as <-.
destruct Ord as (_ & Hp & Fmin & Order & _);specialize (Room Order).
destruct (Ready z u q ltac:(pose proof (w2n_lt sp);lia) Tail) as (Val & Field & Other).
intros a Before;change(memory u a=memory s a);rewrite Other by(left;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem leaf_old_heap {F} (s t:state 64 F) hp fp sp path len flag p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O Cn P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & vi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & vp & vn & total & ->).
assert (Fr:Qz90.framed s (set_locals ls (dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & val & allocated & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof (four_word_leaf _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call) as Fresh end.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Pz Oz Fresh) as (Pt & Ot).
destruct Fresh as (-> & Room & Ceil & G & Other).
match type of Finish with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "lf") hp /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Lf & Pe & Ne).
destruct (return_after_store _ _ _ _ _ _ Finish) as (a & W1 & Next).
destruct (return_after_store _ _ _ _ _ _ Next) as (b & W2 & Ret).
destruct (store_keeps_bindings _ _ _ _ W1) as (L1 & G1).
destruct (store_keeps_bindings _ _ _ _ W2) as (L2 & G2).
assert (La:has_word a (strlit "lf") hp) by (unfold has_word;rewrite L1;exact Lf).
assert (Na:has_word a (strlit "n") n) by (unfold has_word;rewrite L1;exact Ne).
destruct (stored_word _ _ _ (Var Local (strlit "p")) _ _ (increment_eval entry _ _ (n2w 8) Lf) Pe W1) as (_ & _ & First).
destruct (stored_word _ _ _ (Var Local (strlit "n")) _ _ (increment_eval a _ _ (n2w 16) La) Na W2) as (_ & _ & Second).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP] in Ret;rewrite L2,L1,Lf in Ret.
cbn [option.OPTION_BIND] in Ret;match type of Ret with context [if ?cond then _ else _] => destruct cond end;[injection Ret as <- <-|discriminate Ret].
intros a0 Before;change(memory b a0=memory s a0).
rewrite Second,First;try (intros ->;rewrite frame_slot_offset in Before by(pose proof(w2n_lt(heap_next hp(n2w 64)));lia);lia).
change(memory allocated a0=memory s a0);rewrite Other by(left;lia);apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
Qed.
End Qz345.

Module Qz346.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz9e Qz4f Qz99.
Import Parameters.
Import Qz9f Qz9a.
Import Qza3 Qza1 Qza5 Qz4e Qz68 Qza8 Qz93.
Import Qza9 Qzaa Qza4 Qza6 Qz338.
Import Qz344 Qz345.
Lemma branch_record_heap {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 8)%w=Word(n2w 2) /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & Fields & High).
split;[exact Val|split;[exact (proj1(proj2 Fields))|exact High]]. }
exact(scratch_record_heap (strlit "rec2") s t hp fp sp out (fun u q=>memory u(q+n2w 8)%w=Word(n2w 2)) C Ptr O Ready E).
Qed.

Theorem branch_node_heap {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
pose proof(branch_record_heap entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame) as Keep.
intros a Before;change(memory u a=memory s a);rewrite Keep by lia;apply Other;left;lia.
Qed.

Lemma extension_record_heap {F} (s t:state 64 F) hp fp sp arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> old_heap_words s t hp.
Proof.
intros C Ptr O A P Narg Cn E.
apply after_mpt_guard in E;[|exact C].
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
exact(scratch_record_heap _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E).
Qed.
End Qz346.

Module Qz347.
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

Import Qza4 Qza6 Qz344 Qz345 Qz346 Qz9f.
Theorem pair_prefix_old_heap {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ arena_pointers entry hp' fp sp /\ ordered_arenas hp' fp sp /\ w2n hp<=w2n hp' /\
old_heap_words s entry hp /\ has_word entry (strlit "arr") arr /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
FLOOKUP (locals entry) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(compact_continuation,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
pose proof (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & key & size & total & ->).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(compact_call_old_heap _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as Old;destruct (compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as (len & flag & -> & Fit & Room & Pt & Ot & High2) end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(heap_next hp (n2w 2*size)%w),hp,len,flag.
split;[exact (mapped_preserved _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change (memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as (_ & H & Fp & _);lia.
- repeat split;try reflexivity;try exact Finish;
unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.

Theorem pair_old_heap {F} (s t:state 64 F) hp fp sp arr p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->old_heap_words s t hp.
Proof.
intros M P O A N Size E.
destruct(pair_prefix_old_heap s t hp fp sp arr p n out M P O A N Size E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & Old & Au & Src & Sz & Cn & G & Mem & Finish).
assert(After:old_heap_words u final next ->old_heap_words s t hp)
by(intros End a Fit;rewrite Mem,End by lia;apply Old,Fit).
destruct(pair_arms u final out Finish) as [Leaf|Ext];apply After.
- exact(leaf_old_heap u final next fp sp path len flag p n out Mu Pu Ou Cn Src Sz Leaf).
- exact(extension_record_heap u final next fp sp arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Au Src Sz Cn Ext).
Qed.
Theorem list_old_heap {F} (s t:state 64 F) hp fp sp p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E.
destruct(decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:has_word entry(strlit "p")p) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Ne:has_word entry(strlit "n")n) by(unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (Room & Alloc & Ord & Low & High).
- change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room.
pose proof(pair_old_heap entry final (heap_next hp(n2w 32)) fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair) as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
- change(w2n hp+272<=w2n(heap_next hp(n2w 272))) in Room.
pose proof(branch_node_heap entry final (heap_next hp(n2w 272)) fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch) as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
Qed.
End Qz347.

Module Qz348.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qz339 Qzab Qz344 Qz347.
Theorem decode_step_old_heap {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- intros a Fit;apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(list_old_heap body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List) as Keep.
intros a Fit;change(memory v a=memory s a);rewrite Keep by exact Fit;apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
Qed.

Corollary decode_call_old_heap {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_old_heap _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qzac Qz33e Qz65 Qz60 Qzb2 Qz40 Qz66.
Theorem push_iteration_old_heap {F} (s t:state 64 F) hp fp sp root fs :
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->old_heap_words s t hp.
Proof.
intros (M & Ptr & O & Top & Mode & Chain & Owners & _) E;rewrite(enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
pose proof(decode_call_old_heap _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as Keep.
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]];rewrite V in D.
- rewrite(child_decode_tail entry u (n2w 0) D Tail);exact Keep.
- rewrite(child_decode_tail entry u child D Tail);exact Keep.
- pose proof(record_decode_tail entry u q D Tail) as Install.
destruct(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as (_ & Other).
intros a Fit;change(memory u a=memory s a);rewrite Other;[apply Keep,Fit|intros ->;destruct O as (_ & Hp & Fp & _);lia].
Qed.
End Qz348.

Module Qz349.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz9a.
Import Parameters.
Import Qz344 Qz9b.
Definition resolved_at (v:panSem.v 64) (hp:word 64) := forall ptr,
v=panSem.RStruct [ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr=n2w 0 \/ ptr=hp.
Theorem resolve_step_heap {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp /\ resolved_at out hp.
Proof.
intros M Ptr O E;assert(Fp:w2n hp<=w2n fp) by(destruct O as (_ & A & B & _);lia);unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as (_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;discriminate]. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as (_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;injection H as <-;auto]. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
destruct PostDB as (_ & _ & _ & Low & _);split;[intros addr Fit;apply(proj2(proj2 Low));lia|intros ptr Eq;discriminate]. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ P O Fresh) as [NewP NewO].
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
split;[|intros ptr Eq;injection Eq as <-;auto].
intros addr Fit;change(memory alloc addr=memory s addr);rewrite Outside by(left;lia);apply(proj2(proj2 Low));lia.
Qed.

Import Qza7 Qzb2 Qz8a.
Theorem resolve_iteration_heap {F} (s t:state 64 F) hp fp sp root f fs :
witness_configuration s hp fp sp root (f::fs) 2 ->evaluate(snd witness_loop,s)=(None,t) ->
old_heap_words s t hp /\ (has_word t empty_mode (n2w 0) -> exists child,
has_word t(strlit "result")child /\ (child=n2w 0 \/ child=hp)).
Proof.
intros (M & Ptr & O & T & Mode & Chain & _ & _) E.
rewrite(enter_resolution s Mode) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & Body & ->).
set (start:=set_var (strlit "arr") arr s) in Body.
destruct (normal_bind _ _ _ _ _ _ _ Body) as (args & pc & ls & rt & v & done0 & z & _ & L & Run & Tail & ->).
assert (D:FLOOKUP guest_table (strlit "_resolve_step")=
Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__resolve_step,Comb [One;One;One;One]))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "_resolve_step") args=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set (input:=entry) in * end.
destruct(resolve_step_heap input done0 hp fp sp v M Ptr O Run) as (Low & Fresh).
destruct (resolve_step_post input done0 hp fp sp v M Ptr O Run) as (hp' & Mono & O' & P & High & Output).
set (after:=set_var (strlit "r") v (set_locals (locals start) done0)) in Tail.
change (evaluate(resolve_tail,after)=(None,z)) in Tail.
assert (Top:has_word after top_key root).
{ unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert (Saved:FLOOKUP (locals after) (strlit "r")=Some v).
{ unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }

assert(Post:old_heap_words s z hp).
{ intros a Fit;rewrite(resolve_tail_footprint after z root v hp' Top Saved Output Tail a);[apply Low,Fit|].
intros ->;destruct Chain as (_ & Lo & Upper & _);destruct O as (_ & H & Lw & Order & _).
rewrite frame_slot_offset in Fit by(assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate);lia);lia. }
split;[exact Post|];intros Returned;destruct Output as [(child & V & Bound)|(data & size & hash & V)];rewrite V in Saved.
- destruct(resolved_witness_state false after z root child (n2w 0) (n2w 0) (w2n sp) scratchEnd f fs 0
Top Saved ltac:(vm_compute;discriminate) ltac:(eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];exact(High a B)|exact Chain]) Tail)
as (_ & _ & Res & _);exists child;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|exact(Fresh child V)].
- destruct(descending_result after z root data size hash (w2n sp) scratchEnd f fs Top Saved ltac:(vm_compute;discriminate)
ltac:(eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];exact(High a B)|exact Chain]) Tail) as (_ & Md & _).
assert(Bad:has_word (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) empty_mode (n2w 1)) by (apply leave_word;[discriminate|apply leave_word;[discriminate|exact Md]]).
unfold has_word in Returned;rewrite Bad in Returned;discriminate.
Qed.
End Qz349.

Module Qz34a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz68 Qz9a Qz99 Qza5 Qza6 Qza9 Qz63 Qz4e Qz4f Qza3 Qz3.
Import Qz338 Qz4d Qz67 Qz51 Qz8c.
Import Ast.
Definition extension_node_writes nib len child:field_writes:=
[(0,n2w 2);(8,n2w 0);(16,n2w 0);(24,n2w 0);(32,nib);(40,len);(48,child)].
Lemma extension_node_trace {F} (s:state 64 F) q nib len child:
has_word s(strlit "nd") q ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->
store_trace s q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext).
Proof.
unfold has_word;intros Nd Nib Len Child;cbv [node_tail function_body guestFn_node_new_ext body extension_node_writes store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Local Opaque evaluate guest_table.
Theorem new_extension_fields {F} (s t:state 64 F) nib len child out:
code s=guest_table ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\ memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 32)%w=panSem.Word nib /\
memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st) in Init end.
destruct(heap_alloc_return callee u (n2w 56) ptr Code ltac:(unfold has_word;change(FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity) Init) as (q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u)) in Fields.
assert(T:store_trace entry q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext)).
{ apply extension_node_trace;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl T Fields) as (Val & _ & Mem).
exists q;split;[exact Val|];cbn [leave_local set_locals memory].
assert(Fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) (extension_node_writes nib len child)) by repeat constructor.
repeat split.
all: rewrite (Mem _),read_written_offset;[reflexivity|reflexivity|exact Fit].
Qed.
End Qz34a.

Module Qz34b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz68 Qz9a Qz99 Qza5 Qza6 Qza9 Qz63 Qz4e Qz4f Qza3 Qz3.
Import Qz338 Qz4d Qz67 Qz51 Qz8c.
Import Ast.
Import Qz34a Qz65 Qz92 Qz93 Qz94 Qz91 Qz60 Qz4a Qz51 Qz1c Qz55 Qz56 Qz75 Qz3e.
Import alist.
Import list.
Local Opaque guest_table evaluate.
Import Qz18 Qz50 Qz64 Qz344 Qz33d Qz98 Qzad.
Lemma finish_cached_fields_only {F} key (s t:state 64 F) q rec:
has_word s key q ->has_word s top_key rec ->evaluate(finish_node_fields key,s)=(None,t) ->
forall a,a<>(q+n2w 8)%w -> a<>(q+n2w 16)%w -> memory t a=memory s a.
Proof.
intros Q R E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & Pop).
destruct(copy_frame_field_effect key 8 48 s u q rec Q R A) as (Lu & _ & _ & M1).
assert(Qu:has_word u key q) by(unfold has_word;rewrite Lu;exact Q).
assert(Ru:has_word u top_key rec) by(unfold has_word;rewrite Lu;exact R).
destruct(copy_frame_field_effect key 16 56 u v q rec Qu Ru B) as (_ & _ & _ & M2).
destruct(seq_done _ _ _ _ Pop) as (z & First & Last).
assert(Keep: memory t=memory v).
{ unfold restore_slot in First;rewrite evaluate_eqn in First,Last;cbn [evaluate_body] in First,Last.
destruct(eval _ _) in First;[|discriminate];destruct(is_valid_value _ _ _ _) in First;[injection First as <-|discriminate].
destruct(eval _ _) in Last;[|discriminate];destruct(is_valid_value _ _ _ _) in Last;[injection Last as <-|discriminate];reflexivity. }
intros a D8 D16;rewrite Keep,M2,M1 by assumption;reflexivity.
Qed.
Lemma hash_store_only {F} (s t:state 64 F) rv :
has_word s (strlit "result") rv ->
evaluate(write_hash,s)=(None,t) ->
forall a,a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros R E;cbv [write_hash resume_nonempty witness_loop snd function_body guestFn__decode_witness_node_body body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] eqn:G end;try discriminate E.
destruct (negb _).
- cbn [eval extra.OPT_MMAP] in G;destruct (FLOOKUP (locals s) (strlit "hash")) as [[[h]| | ]|] eqn:H;try discriminate G.
destruct (stored_word s t (increment (strlit "result") (n2w 24)) (Var Local (strlit "hash")) _ h (increment_eval s _ rv (n2w 24) R) H E) as (_ & _ & Other).
exact Other.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
Qed.

Lemma resume_extension_heap {F} (s t:state 64 F) hp fp sp root :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root ->
evaluate(resume_extension,s)=(None,t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O Top E.
destruct (seq_done _ _ _ _ E) as (u & Guard & Rest).
pose proof (mpt_fail_guard _ _ s u (proj1 M) Guard) as ->.
destruct (normal_decl _ _ _ _ _ _ Rest) as (ck & z & Read & B & ->).
set (start:=set_var (strlit "ck") ck s) in B.
destruct (seq_done _ _ _ _ B) as (v & Guard2 & Build).
pose proof (mpt_fail_guard _ _ start v (proj1 M) Guard2) as ->.
destruct (normal_bind _ _ _ _ _ _ _ Build) as (args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "node_new_ext") args=Some(pc,(ls,rt))) in L;rewrite C in L.
pose proof (extension_call_fresh _ _ _ _ (dec_clock start) alloc hp fp sp value L C Ptr O Run) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Ptr O Fresh) as (NewPtr & NewOrder).

destruct Fresh as (-> & Room & Ceiling & _ & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Keys:has_word entry (strlit "ex") hp /\ has_word entry top_key root).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
intros a Before;change(memory y a=memory s a).
rewrite(finish_cached_fields_only (strlit "ex") entry y hp root (proj1 Keys)(proj2 Keys) Tail a);
try(intros ->;rewrite frame_slot_offset in Before by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia).
change(memory alloc a=memory s a);apply Outside;left;lia.
Qed.


Import Qz62 Qz98.
Theorem extension_iteration_heap {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof(resume_extension_heap z u hp fp sp root (mapped_preserved _ _ _ _ Update M) Pz O Tz Run) as Kept.
pose proof(hash_store_only start z rv (Local (strlit "result") rv ltac:(discriminate) R) Update) as Hash.
intros a Fit Away;change(memory u a=memory s a);rewrite Kept by exact Fit;apply Hash,Away.
Qed.
End Qz34b.

Module Qz34c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz34b Qz344.
Lemma value_prefix_outside {F} p (shape:value_prefix p) : forall (s t:state 64 F) node ptr len tag total,
w2n node+176<=dimword 64 -> bv_bindings s node ptr len tag total ->
evaluate(p,s)=(None,t) -> forall a,outside_allocation node 176 a ->memory t a=memory s a.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
- destruct (assignment_state _ _ _ _ E) as (v & _ & ->);intros;reflexivity.
- destruct bind as (B & V).
assert (W:exists w,eval s (RField field (Var Local branch_value_key))=Some(ValWord w)).
{ destruct H0 as [->| ->];cbn [eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as [w W];destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ B) W E) as (_ & _ & Same).
intros x [Lo|Hi];apply Same;intros ->;rewrite frame_slot_offset in * by lia;lia.
- destruct(seq_done _ _ _ _ E) as (u & A & B).
pose proof(value_prefix_sound a shape1 s u node ptr len tag total fit bind A) as First.
intros x Outside;rewrite(IHshape2 u t node ptr len tag total fit (value_bindings_preserved _ _ _ _ _ _ _ First bind) B x Outside).
exact(IHshape1 s u node ptr len tag total fit bind A x Outside).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Lemma last_value_heap {F} (s t:state 64 F) br root prev lo ptr len tag total :
code s=guest_table -> has_word s top_key root -> memory s root=Word prev -> lo<=w2n root ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo ->
evaluate(last_branch_tail,s)=(None,t) -> forall a,outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros Code Top Link Low Bind Room E.
destruct (Qz40.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
set (start:=set_var occupancy_key occ s) in *.
destruct (seq_done _ _ _ _ Body) as (u & Update & Rest).
destruct (seq_done _ _ _ _ Rest) as (v & Guard & Save).
assert (Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (B':bv_bindings start br ptr len tag total) by (apply (value_bindings_preserved s start);assumption).
pose proof (value_prefix_sound last_value_updates guest_last_value_updates start u br ptr len tag total ltac:(pose proof (w2n_lt root);lia) B' Update) as Effect.
pose proof (value_effect_trans s start u br Tmp Effect) as [L G Other].
assert (CodeU:code u=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof (mpt_fail_guard _ _ u v CodeU Guard) as ->.

assert (T:has_word u top_key root) by (unfold has_word;rewrite L by discriminate;exact Top).
assert (Br:has_word u branch_node_key br) by (unfold has_word;rewrite L by discriminate;exact (proj1 Bind)).
pose proof(value_prefix_outside _ guest_last_value_updates start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia) B' Update) as Keep.
intros a Out;change(memory z a=memory s a).
rewrite(finish_cached_fields_only branch_node_key u z br root Br T Save a);[apply Keep,Out| |].
all:intros ->;destruct Out as [Lo|Hi];rewrite frame_slot_offset in * by(pose proof(w2n_lt root);lia);lia.
Qed.

Lemma last_slot_heap {F} (s t:state 64 F) hp fp sp hi br root prev fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a -> memory t a=memory s a.
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & Heap & High) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.

assert (Low:w2n sp<=w2n root) by exact (proj1 (proj2 Chain)).
assert (LinkZ:memory after root=Word prev) by (change (memory z root=Word prev);rewrite High by exact Low;exact Link).
pose proof(last_value_heap after y br root prev (w2n sp) ptr len _ _ Cz (Local top_key root ltac:(discriminate) ltac:(discriminate) T) LinkZ Low Bind Room Rest) as Keep.
intros a Fit Out;change(memory y a=memory s a);rewrite Keep by exact Out;apply(proj2(proj2 Heap));destruct O as (_ & H & Fp & _);lia.
Qed.
End Qz34c.

Module Qz34d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Import Qz34c Qz344.
Lemma occupancy_old_heap {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma advance_cursor_heap {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
intros a Above;change (memory v a=memory s a);apply Other;intros ->;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset in Above by lia;lia.
Qed.

Lemma last_cursor_heap {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a -> memory t a=memory s a.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
exact(last_slot_heap start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test).
Qed.
End Qz34d.

Module Qz34e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Import Qzb0.
Import Qz33c Qz33b.
Import Qz34d Qz34b.
Lemma branch_updates_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_old_heap u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(Space:w2n hp<=w2n sp) by(destruct O as (_ & H & Fp & SP & _);lia).
assert(End:forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory v a).
{ destruct(N.ltb_spec slot 15) as [Small|Last].
- intros a Fit _;apply(advance_cursor_heap v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor);lia.
- assert(slot=15) by lia;subst slot;apply(last_cursor_heap v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P. }
intros a Fit Out;rewrite End by assumption;rewrite Middle by lia;apply Other;intros ->;destruct Out as [Lo|Hi];rewrite frame_slot_offset in * by(pose proof(w2n_lt sp);lia);lia.
Qed.
Lemma resume_branch_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

exact(branch_updates_heap entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem branch_iteration_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_heap z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
intros a Fit Away Out;change(memory u a=memory s a);rewrite Resume by assumption;exact(hash_store_only start z rv (Local (strlit "result") rv ltac:(discriminate) R) Update a Away).
Qed.
End Qz34e.

Module Qz34f.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e Qz98.
Definition return_alias {F} (s:state 64 F) a :=
has_word s empty_mode (n2w 0) /\ exists root child,has_word s top_key root /\ root<>n2w 0 /\
has_word s(strlit "result")child /\ (a=(child+n2w 24)%w \/
(exists br,memory s(root+n2w 8)%w=Word(n2w 2) /\ memory s(root+n2w 16)%w=Word br /\
w2n br<=w2n a<w2n br+176)).
Definition heap_mark {F} (s:state 64 F) hp:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Lemma body_heap_frame {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode ->evaluate(snd witness_loop,s)=(None,t) ->
(exists next,heap_mark t next /\ w2n hp<=w2n next) /\
forall a,w2n a+8<=w2n hp -> ~return_alias s a -> memory t a=memory s a.
Proof.
intros C Run;pose proof C as (M & P & O & Top & Md & Ch & Own & Mode).
assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp) by(destruct O as (_ & A & B & D & _);lia).
destruct Mode as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as (next & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(proj1(resolve_iteration_heap s t hp fp sp root f fs C Run)),Fit].
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);split;[exists hp;split;[exact(proj1 P)|lia]|intros;reflexivity].
+ assert(NZ:=proj1 Ch).
assert(Away:forall a,~return_alias s a ->a<>(child+n2w 24)%w).
{ intros a Clean Eq;apply Clean;split;[exact Md|exists root,child;auto]. }
destruct f as [|slot].
* destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia) Cap Ch Run)
as (prev & _ & _ & _ & Pt & _ & Size & _).
split;[eexists;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
exact(extension_iteration_heap s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia) Cap Ch Run a Fit (Away a Clean)).
* destruct(proj1 Own) as (br & Field & Limit).
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run)
as (next & frames & m & _ & _ & Pt & _).
split;[exists hp;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
apply(branch_iteration_heap s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run a Fit (Away a Clean)).
destruct(N.lt_ge_cases (w2n a)(w2n br)) as [L|L];[left;exact L|right].
destruct(N.le_gt_cases (w2n br+176)(w2n a)) as [G|G];[exact G|exfalso;apply Clean].
split;[exact Md|exists root,child;repeat split;try assumption;right;exists br].
destruct Ch as (_ & _ & _ & (_ & K & _) & _);repeat split;assumption || lia.
- destruct(decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run) as (next & sp' & top & frames & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(push_iteration_old_heap s t hp fp sp root fs C Run),Fit].
Qed.
End Qz34f.

Module Qz350.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz9e Qz4f Qz99.
Import Parameters.
Import Qz9f Qz9a.
Import Qza3 Qza1 Qza5 Qz4e Qz68 Qza8 Qz93.
Import Qza9 Qzaa Qza4 Qza6.
Definition fresh_decode {F} (t:state 64 F) out (floor:word 64) :=
(forall child,out=panSem.RStruct[ValWord(n2w 0);ValWord child] -> child=n2w 0 \/ w2n floor<=w2n child) /\
(forall q,out=built_record q ->memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n floor<=w2n br).
Lemma fresh_decode_transport {F} (s t:state 64 F) out lo hi:
memory t=memory s ->w2n lo<=w2n hi ->fresh_decode s out hi ->fresh_decode t out lo.
Proof.
intros Mem Le [Child Br];split.
- intros ptr V;destruct(Child ptr V);auto;right;lia.
- intros q V Tag;rewrite Mem in Tag;destruct(Br q V Tag) as (b & P & H);exists b;rewrite Mem;split;[exact P|lia].
Qed.
Lemma branch_record_payload {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
fresh_decode t out br.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 16)%w=Word br /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & _ & High).
split;[exact Val|split;[exact (initialized_branch_pointer entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 16)%w=Word br) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
split;[intros child V;rewrite Val in V;discriminate|intros r V Kind;rewrite Val in V;injection V as <-;exists br;rewrite Mem;split;[exact Node|lia]].
Qed.

Theorem branch_decode_fresh {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(branch_record_payload entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame).
Qed.


Theorem pair_decode_fresh {F} (s t:state 64 F) hp fp sp arr p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) -> fresh_decode t out hp.
Proof.
intros M P O Arr Src Narg Run.
destruct(decode_pair_prefix s t hp fp sp arr p n out M P O Arr Src Narg Run)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Nu & Size & Cn & G & Mem & Finish).
apply(fresh_decode_transport final t out hp next Mem Rise).
destruct(pair_arms u final out Finish) as [Leaf|Ext].
- destruct(decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Nu Size Leaf) as (Val & _).
split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;right;lia|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(extension_record_owner u final next fp sp (n2w 0) [] arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou eq_refl I Au Nu Size Cn Ext)
as ((q & Val & _ & _ & _ & _ & _ & Fields & _) & _).
split;[intros c Eq;rewrite Val in Eq;discriminate|intros r Eq Tag;rewrite Val in Eq;injection Eq as <-].
change(memory final(q+n2w 8)%w=Word(n2w 1)) in Fields;rewrite Fields in Tag;discriminate.
Qed.
Theorem list_decode_fresh {F} (s t:state 64 F) hp fp sp p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->fresh_decode t out hp.
Proof.
intros M P O Src Narg Run.
destruct(decode_list_dispatch s t hp fp sp out M P O Run) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:has_word entry(strlit "p")p) by(unfold has_word;rewrite Local by discriminate;exact Src).
assert(Ne:has_word entry(strlit "n")n) by(unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (Size & Alloc & Ord & _).
- change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Size.
apply(fresh_decode_transport final t out hp (heap_next hp(n2w 32)) Mem ltac:(lia));exact(pair_decode_fresh entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair).
- change(w2n hp+272<=w2n(heap_next hp(n2w 272))) in Size.
apply(fresh_decode_transport final t out hp (heap_next hp(n2w 272)) Mem ltac:(lia));exact(branch_decode_fresh entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch).
Qed.
End Qz350.

Module Qz351.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qz350 Qzab.
Theorem decode_step_fresh {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;auto|intros q Eq;rewrite Val in Eq;discriminate].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(list_decode_fresh body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List).
Qed.

Corollary decode_call_fresh {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_fresh _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qzac Qz33e Qz65 Qz60 Qzb2 Qz40 Qz66 Qz64.
Theorem decode_iteration_origin {F} (s t:state 64 F) hp fp sp root fs:
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->
(has_word t empty_mode (n2w 0) /\ has_word t top_key root /\
exists child,has_word t(strlit "result")child /\ (child=n2w 0 \/ w2n hp<=w2n child)) \/
(exists q,has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ memory t q=Word root /\
w2n q+88<=w2n sp /\ (memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n hp<=w2n br)).
Proof.
intros (M & Ptr & O & Top & Mode & Chain & Owners & _) E;rewrite(enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
destruct(decode_call_fresh _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as [ChildOrigin BranchOrigin].
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).

assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
has_word (leave_local s u (strlit "d")) empty_mode(n2w 0) /\ has_word (leave_local s u (strlit "d")) top_key root /\
exists c,has_word (leave_local s u (strlit "d"))(strlit "result")c /\ (c=n2w 0 \/ w2n hp<=w2n c)).
{ intros child V;rewrite V in D;rewrite(child_decode_tail entry u child D Tail).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|unfold has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
exists child;split;[apply leave_word;[discriminate|unfold has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact(ChildOrigin child V)]. }
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- left;exact(Child _ V).
- left;exact(Child _ V).
- rewrite V in D;pose proof(record_decode_tail entry u q D Tail) as Install.
destruct(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as (Stored & Keep).
assert(Lim:w2n sp<=scratchEnd) by(destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install) as (_ & Top' & Mode' & _).
right;exists q;split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|split;[exact Stored|split;[exact Room|]]]].
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q) by(intros i B Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia).
intros K;change(memory u(q+n2w 8)%w=Word(n2w 2)) in K;rewrite Keep in K by(apply Away;lia).
destruct(BranchOrigin q V K) as (br & Loc & Lo);exists br;split;[change(memory u(q+n2w 16)%w=Word br);rewrite Keep by(apply Away;lia);exact Loc|exact Lo].
Qed.
End Qz351.

Module Qz352.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Lemma occupancy_keeps_owner {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Lemma cursor_keeps_owner {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite !frame_slot_offset in Eq by lia;lia.
Qed.


Lemma updates_keep_owner {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_keeps_owner u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
rewrite(cursor_keeps_owner v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor),Middle.
apply High;destruct Chain as (_ & Low & Limit & _);rewrite frame_slot_offset by lia;lia.
Qed.
Lemma resume_keeps_owner {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

exact(updates_keep_owner entry v hp fp sp hi br root rv slot fs Small M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem iteration_keeps_owner {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
slot<15 -> mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> memory t(root+n2w 16)%w=memory s(root+n2w 16)%w.
Proof.
intros Small M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_keeps_owner z u hp fp sp hi br root rv slot fs Small (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
change(memory u(root+n2w 16)%w=memory s(root+n2w 16)%w);rewrite Resume;apply Copy;lia.
Qed.
End Qz352.

Module Qz353.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e Qz98.
Import Qz351 Qz34f Qz352.
Definition branch_disjoint (mem:word64->word_lab 64) root a :=
mem(root+n2w 8)%w=Word(n2w 2) -> exists br,mem(root+n2w 16)%w=Word br /\ outside_allocation br 176 a.
Inductive disjoint_stack (a:word64) (mem:word64->word_lab 64):word64->Prop :=
| disjoint_empty:disjoint_stack a mem(n2w 0)
| disjoint_push root prev:root<>n2w 0 ->mem root=Word prev ->branch_disjoint mem root a ->disjoint_stack a mem prev ->disjoint_stack a mem root.
Lemma disjoint_head a mem root:root<>n2w 0 ->disjoint_stack a mem root ->
exists prev,mem root=Word prev /\ branch_disjoint mem root a /\ disjoint_stack a mem prev.
Proof. intros NZ H;inversion H;subst;[contradiction|eauto]. Qed.
Lemma disjoint_fields mem mem' root a:
(forall i,i<32 ->mem'(root+n2w i)%w=mem(root+n2w i)%w) ->
branch_disjoint mem root a ->branch_disjoint mem' root a.
Proof. intros Same Old Tag;rewrite Same in Tag by lia;destruct(Old Tag) as (br & Ptr & D);exists br;rewrite Same by lia;auto. Qed.
Lemma disjoint_stack_frame a fs mem mem' lo hi root:
hi<=dimword 64 ->witness_chain mem lo hi root fs -> disjoint_stack a mem root ->
(forall x,lo<=w2n x<hi ->mem' x=mem x) ->disjoint_stack a mem' root.
Proof.
revert lo root;induction fs as [|f fs IH];intros lo root Cap Ch Stack Same.
- change(root=n2w 0) in Ch;subst;constructor.
- destruct Ch as (NZ & Low & Fit & _ & prev & Link & Ch).
destruct(disjoint_head _ _ _ NZ Stack) as (p & L & Fields & Rest);rewrite Link in L;injection L as <-.
apply(disjoint_push a _ root prev);[exact NZ|rewrite Same by lia;exact Link| |].
+ apply(disjoint_fields mem);[intros i B;apply Same;rewrite frame_slot_offset by lia;lia|exact Fields].
+ apply(IH (w2n root+88) prev Cap Ch Rest);intros x B;apply Same;lia.
Qed.


Definition hash_disjoint a (child:word64) :=w2n child+32<=dimword 64 -> a<>(child+n2w 24)%w.
Lemma new_hash_disjoint a child: w2n a<w2n child ->hash_disjoint a child.
Proof. intros Below Fit Eq;subst;rewrite frame_slot_offset in Below by lia;lia. Qed.
Lemma branch_hash_disjoint a br:outside_allocation br 176 a ->hash_disjoint a br.
Proof. intros [Lo|Hi] Fit Eq;subst;rewrite frame_slot_offset in * by lia;lia. Qed.
Definition protected_cell {F} (s:state 64 F) a:=
(exists root,has_word s top_key root /\ disjoint_stack a (memory s) root) /\
(has_word s empty_mode(n2w 0) ->forall c,has_word s(strlit "result")c ->hash_disjoint a c).
Lemma same_local_word {F} (s:state 64 F) k x y:has_word s k x ->has_word s k y ->x=y.
Proof. unfold has_word;intros X Y;rewrite X in Y;now injection Y. Qed.

Lemma decode_protected_cell {F} (s t:state 64 F) hp fp sp root fs a:
witness_configuration s hp fp sp root fs 1 ->protected_cell s a ->w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd witness_loop,s)=(None,t) ->protected_cell t a.
Proof.
intros C ([old [T Stack]] & _) Fit At Run;pose proof C as (M & P & O & Top & Md & Ch & Own & _).
pose proof(same_local_word s _ _ _ Top T) as <-.
destruct(decode_iteration_slice s t hp fp sp root fs M P O Top Md Ch Own Run) as (High & _).
assert(Old:disjoint_stack a (memory t) root) by(apply(disjoint_stack_frame a fs (memory s) _ (w2n sp) scratchEnd root ltac:(vm_compute;discriminate) Ch Stack);intros x [L _];apply High,L).
destruct(decode_iteration_origin s t hp fp sp root fs C Run) as [(Mode & R & child & Res & Origin)|(q & R & Mode & Link & Room & Fields)].
- split;[exists root;auto|intros _ c V;pose proof(same_local_word t _ _ _ Res V) as <-].
destruct Origin as [->|Bound];[exact(fun _=>At)|apply new_hash_disjoint;lia].
- split;[exists q;split;[exact R|]|intros Bad;pose proof(same_local_word t _ _ _ Mode Bad) as Eq;discriminate Eq].
destruct(classical_dec(q=n2w 0)) as [->|NZ];[constructor|apply(disjoint_push a _ q root NZ Link);[|exact Old]].
intros Tag;destruct(Fields Tag) as (br & Ptr & B);exists br;split;[exact Ptr|left;lia].
Qed.
Lemma resolve_protected_cell {F} (s t:state 64 F) hp fp sp root f fs a:
witness_configuration s hp fp sp root (f::fs) 2 ->protected_cell s a -> w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w -> evaluate(snd witness_loop,s)=(None,t) ->protected_cell t a.
Proof.
intros C ([old [T Stack]] & _) Fit At Run;pose proof C as (M & P & O & Top & Md & Ch & Own & _).
pose proof(same_local_word s _ _ _ Top T) as <-.
assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate).
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as (h & m & _ & _ & _ & Top' & _ & _ & Other & _).
destruct(resolve_iteration_heap s t hp fp sp root f fs C Run) as (_ & Result).
split;[exists root;split;[exact Top'|]|intros Mode c V;destruct(Result Mode) as (child & Res & Origin);pose proof(same_local_word t _ _ _ Res V) as <-;destruct Origin as [->| ->];[exact(fun _=>At)|apply new_hash_disjoint;lia]].
destruct Ch as (NZ & Lo & Size & _ & prev & Link & Ch).
destruct(disjoint_head _ _ _ NZ Stack) as (old & Ptr & Fields & Rest);rewrite Link in Ptr;injection Ptr as <-.
assert(Off:forall i,i<88 -> w2n(root+n2w i)%w=w2n root+i) by(intros;apply frame_slot_offset;lia).
apply(disjoint_push a _ root prev NZ).
- rewrite Other;[exact Link|lia|intro Eq;apply(f_equal w2n) in Eq;rewrite Off in Eq by lia;lia].
- apply(disjoint_fields (memory s));[|exact Fields];intros i B;apply Other;[rewrite Off by lia;lia|intro Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia].
- apply(disjoint_stack_frame a fs (memory s) _ (w2n root+88) scratchEnd prev Cap Ch Rest);intros x B;apply Other;[lia|intros ->;rewrite Off in B by lia;lia].
Qed.
End Qz353.

Module Qz354.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e Qz98.
Import Qz351 Qz34f Qz352.
Import Qz353.
Lemma branch_protected_cell {F} (s t:state 64 F) hp fp sp root child slot fs a:
witness_configuration s hp fp sp root (BranchFrame slot::fs) 0 ->has_word s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->evaluate(snd witness_loop,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room ([old [T Stack]] & Allowed) Run;pose proof C as (M & P & O & Top & Md & Ch & Own & _).
pose proof(same_local_word s _ _ _ Top T) as <-.
destruct(proj1 Own) as (br & Field & Fit).
assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp) by(destruct O as (_ & A & B & D & _);lia).
pose proof(branch_iteration_link s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run) as Links.
pose proof(branch_iteration_frame s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run) as High.
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run)
as (q & frames & m & R & Mode & _ & Ch' & _ & Cases).
pose proof Ch as (NZ & Low & Upper & (_ & Tag & _) & prev & Link & Tail).
destruct(disjoint_head _ _ _ NZ Stack) as (other & L & Fields & Rest);rewrite Link in L;injection L as <-.
destruct(Fields Tag) as (other & Ptr & Away);rewrite Field in Ptr;injection Ptr as <-.
assert(Older:disjoint_stack a (memory t) prev).
{ apply(disjoint_stack_frame a fs (memory s) _ (w2n root+88) scratchEnd prev Cap Tail Rest);intros x [Lo _];apply High,Lo. }
unfold cursor_link in Links;destruct Cases as [(Small & _ & _ & ->)|(Last & Child & _ & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small) in Links;destruct Links as (Endpoint & Same).
split;[exists root;split;[exact Endpoint|]|intros Bad;pose proof(same_local_word t _ _ _ Mode Bad) as Eq;discriminate Eq].
apply(disjoint_push a _ root prev NZ);[rewrite Same;exact Link| |exact Older].
intros _;exists br;split;[|exact Away].
rewrite(iteration_keeps_owner s t hp fp sp scratchEnd br root child slot fs Small M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run);exact Field.
- subst slot;destruct Links as (old & Ptr & Endpoint);rewrite Link in Ptr;injection Ptr as <-.
split;[exists prev;auto|intros _ c V;pose proof(same_local_word t _ _ _ Child V) as <-;exact(branch_hash_disjoint a br Away)].
Qed.
Lemma extension_protected_cell {F} (s t:state 64 F) hp fp sp root child fs a:
witness_configuration s hp fp sp root (ExtensionFrame::fs) 0 ->has_word s(strlit "result")child ->
w2n child+32<=w2n hp ->protected_cell s a ->w2n a+8<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->protected_cell t a.
Proof.
intros C Res Room ([old [T Stack]] & Allowed) Fit Run;pose proof C as (M & P & O & Top & Md & Ch & Own & _).
pose proof(same_local_word s _ _ _ Top T) as <-.
assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate).
assert(Space:w2n child+32<=w2n sp) by(destruct O as (_ & A & B & D & _);lia).
destruct(extension_iteration_link s t hp fp sp scratchEnd root child fs M P O Top Res Md Space Cap Ch Run) as (prev & Link & Endpoint & High).
destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md Space Cap Ch Run) as (_ & _ & Result & _).
destruct Ch as (NZ & Low & Upper & _ & other & L & Tail);rewrite Link in L;injection L as <-.
destruct(disjoint_head _ _ _ NZ Stack) as (old & L & _ & Rest);rewrite Link in L;injection L as <-.
split;[exists prev;split;[exact Endpoint|]|intros _ c V;pose proof(same_local_word t _ _ _ Result V) as <-;apply new_hash_disjoint;lia].
apply(disjoint_stack_frame a fs (memory s) _ (w2n root+88) scratchEnd prev Cap Tail Rest);intros x [Lo _];apply High;lia.
Qed.
End Qz354.

Module Qz355.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e Qz98.
Import Qz351 Qz34f Qz352.
Import Qz353.
Import Qz354.
Lemma protected_not_alias {F} (s:state 64 F) hp fp sp root fs mode a:
witness_configuration s hp fp sp root fs mode -> protected_cell s a -> ~return_alias s a.
Proof.
intros (_ & _ & _ & Top & Md & Ch & _ & Kind) ([old [T Stack]] & Child) (Mode & q & c & R & NZ & Res & Hit).
pose proof(same_local_word s _ _ _ Top T) as <-;pose proof(same_local_word s _ _ _ Top R) as <-.
destruct Kind as [(-> & _)|[(-> & rv & V & Size)| ->]];pose proof(same_local_word s _ _ _ Md Mode) as Eq;try discriminate Eq.
pose proof(same_local_word s _ _ _ Res V) as <-.
destruct Hit as [Hash|(br & Tag & Ptr & Range)].
- apply(Child Mode c Res ltac:(pose proof(w2n_lt hp);lia));exact Hash.
- destruct(disjoint_head _ _ _ NZ Stack) as (_ & _ & Fields & _);destruct(Fields Tag) as (branch & P & Away).
rewrite Ptr in P;injection P as <-;destruct Away;lia.
Qed.
Lemma body_protected_cell {F} (s t:state 64 F) hp fp sp root fs mode a:
witness_configuration s hp fp sp root fs mode -> protected_cell s a -> w2n a+8<=w2n hp ->
a<>(n2w 0+n2w 24)%w ->evaluate(snd witness_loop,s)=(None,t) -> protected_cell t a.
Proof.
intros C Safe Fit Addr Run;pose proof C as (_ & _ & _ & Top & Md & Ch & _ & Kind).
destruct Kind as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as [|f fs];[contradiction|exact(resolve_protected_cell s t hp fp sp root f fs a C Safe Fit Addr Run)].
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);destruct Safe as ([old [T Stack]] & Allowed).
split;[exists old;split;[unfold has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact Stack]|].
intros _ c V;apply(Allowed Md c);unfold has_word in V;cbn [set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V;exact V.
+ destruct f as [|slot];[exact(extension_protected_cell s t hp fp sp root child fs a C Res Room Safe Fit Run)|exact(branch_protected_cell s t hp fp sp root child slot fs a C Res Room Safe Run)].
- exact(decode_protected_cell s t hp fp sp root fs a C Safe Fit Addr Run).
Qed.
Theorem prefix_preserves_cell {F} (entry last:state 64 F) a hp rank:
witness_ranked entry rank ->heap_mark entry hp ->protected_cell entry a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->witness_prefix entry last ->memory last a=memory entry a.
Proof.
intros Ranked Ptr Old Fit Addr Trace.
assert(Invariant:(exists n,witness_ranked last n) /\ (exists h,heap_mark last h /\ w2n a+8<=w2n h) /\ protected_cell last a /\ memory last a=memory entry a).
{ induction Trace as [|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exists hp;auto|auto]].
- destruct IH as ([n [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & [prev [Prev Room]] & Safe & Mem).
+ change(eval s (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ assert(H:heap_mark s h) by exact(proj1(proj1(proj2 C)));unfold heap_mark in Prev,H;rewrite H in Prev;injection Prev as <-.
destruct(body_heap_frame (dec_clock s) t h fp sp root fs mode C Run) as ([after [Pt Rise]] & Keep).
destruct(witness_body_progress (dec_clock s) t h fp sp root fs mode C Run) as (k & _ & Next).
split;[exists k;exact Next|split;[exists after;split;[exact Pt|lia]|split]].
* exact(body_protected_cell (dec_clock s) t h fp sp root fs mode a C Safe Room Addr Run).
* rewrite(Keep a Room (protected_not_alias s h fp sp root fs mode a C Safe));exact Mem. }
exact(proj2(proj2(proj2 Invariant))).
Qed.
End Qz355.

Module Qz356.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e Qz98.
Import Qz34f.
Import Qz355 Qz353.
Import Qzf0 Qz61 Qz75.
Lemma scan_prefix_end {F} rank (entry s:state 64 F) :
witness_ranked s rank ->witness_prefix entry s ->forall r t,
evaluate(witness_scan,s)=(r,t) ->successful r ->r=None /\ witness_prefix entry t.
Proof.
revert s;induction rank as [rank IH] using(well_founded_induction N.lt_wf_0).
intros s Ranked Path r t E Good;destruct Ranked as [(-> & Stopped)|(hp & fp & sp & root & fs & mode & C & ->)].
- rewrite(stopped_witness s Stopped) in E;injection E as <- <-;auto.
- unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s(fst witness_loop)) as [[[v]| | ]|] eqn:Guard;try solve[injection E as <- _;contradiction].
destruct(bool_decide _) eqn:Nonzero;[injection E as <- <-;auto|].
destruct(clock s=?0) eqn:Clock;[injection E as <- _;contradiction|].
destruct(evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof(witness_ordinary _ _ _ B) as Ex;destruct res;try contradiction;injection E as <- _;contradiction.
+ destruct(witness_body_progress (dec_clock s) u hp fp sp root fs mode C B) as (n & Lt & Next).
apply(IH n Lt u Next);[eapply(prefix_iteration entry s u v Path Guard);[intro Z;subst;discriminate Nonzero|apply N.eqb_neq,Clock|exact B]|exact E|exact Good].
Qed.
Definition return_cell {F} (s:state 64 F) p a cell:=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->memory t a=cell.
Lemma declarations_cell {F} p (s:state 64 F) a cell:
after_declarations s p (fun u=>return_cell u (drop_declarations p) a cell) ->return_cell s p a cell.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (arg & u & V & Run & ->);exact(IH p _ (H _ V) v u Run).
Qed.
Theorem witness_decoder_heap {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->
return_cell s (function_body guestFn__decode_witness_node_body) a (memory s a).
Proof.
intros M P O Fit Away;apply declarations_cell.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cell.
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
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,has_word,empty_mode in Bad;cbn [set_var set_locals locals] in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
pose proof(prefix_preserves_cell entry u a hp _ Rank (proj1 P) Safe Fit Away Path) as Kept.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.
End Qz356.

Module Qz357.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qz8a Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e.
Import Qz34f.
Import Qz355 Qz353.
Import Qzf0 Qz61 Qz75.
Import Qz42 Qza7 Qz98 Qz356.
Definition finished_root {F} (s:state 64 F) := has_word s go_key (n2w 0) /\
has_word s empty_mode(n2w 0) /\ exists c,has_word s(strlit "result")c /\ w2n c+32<=dimword 64.
Lemma body_exit_flag {F} (s t:state 64 F) hp fp sp root fs mode:
witness_configuration s hp fp sp root fs mode ->has_word s go_key(n2w 1) ->
evaluate(snd witness_loop,s)=(None,t) -> has_word t go_key(n2w 1) \/ finished_root t.
Proof.
intros C Go Run;pose proof C as (_ & _ & _ & Top & Md & Ch & _ & Cases).
destruct Cases as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(enter_resolution s Md) in Run;unfold has_word;rewrite(framed_sound go_key resolve_arm eq_refl s t None Run I);exact Go.
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & [= <-] & ->);right.
unfold finished_root,has_word,empty_mode,go_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|pose proof(w2n_lt hp);lia]]].
+ left;rewrite(enter_resume s root Md Top (proj1 Ch)) in Run;unfold has_word;rewrite(framed_sound go_key resume_nonempty eq_refl s t None Run I);exact Go.
- left;rewrite(enter_decode s Md) in Run;unfold has_word;rewrite(framed_sound go_key decode_arm eq_refl s t None Run I);exact Go.
Qed.
Theorem scan_root_cache {F} rank (s t:state 64 F) hp a:
witness_ranked s rank ->heap_mark s hp ->has_word s go_key(n2w 1) -> protected_cell s a ->
w2n a+8<=w2n hp ->a<>(n2w 0+n2w 24)%w ->evaluate(witness_scan,s)=(None,t) ->
exists child next,has_word t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as [rank IH] using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Safe Fit Away E.
destruct Ranked as [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(same_local_word s _ _ _ Go Stop) as Eq;discriminate.
- assert(H:heap_mark s h) by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
change(eval s(fst witness_loop)) with(eval s(Cmp NotEqual (Var Local go_key)(panLang.Const(n2w 0)))) in E.
cbn [eval] in E;rewrite Go in E;cbn [word_cmp ValWord] in E.
destruct(clock s=?0) eqn:NoClock;[discriminate E|].
destruct(evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof(witness_ordinary _ _ _ B) as Ok;destruct res;try contradiction;discriminate E.
+ destruct(body_heap_frame (dec_clock s) u hp fp sp root fs mode C B) as ([next [U Rise]] & _).
pose proof(body_protected_cell (dec_clock s) u hp fp sp root fs mode a C Safe Fit Away B) as Protected.
destruct(body_exit_flag (dec_clock s) u hp fp sp root fs mode C Go B) as [On|(Off & Md & child & Res & Room)].
* destruct(witness_body_progress (dec_clock s) u hp fp sp root fs mode C B) as (k & Lt & R).
destruct(IH k Lt u t next R U On Protected ltac:(lia) Away E) as (child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t)) in E;rewrite(stopped_witness u Off) in E;injection E as <-.
exists child,next;repeat split;[exact Res|exact(proj2 Protected Md child Res Room)|exact U|exact Rise].
Qed.
End Qz357.

Module Qz358.
Import lemmas.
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
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qz8a Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Import Qz33f Qz341 Qz342.
Import Qz343 Qz344 Qz348 Qz349 Qz34b Qz34e.
Import Qz34f.
Import Qz355 Qz353.
Import Qzf0 Qz61 Qz75.
Import Qz42 Qza7 Qz98 Qz356.
Import Qz357.
Definition return_cache {F} (s:state 64 F) p (hp:word64) a :=forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Lemma declarations_cache {F} p (s:state 64 F) hp a:
after_declarations s p (fun u=>return_cache u (drop_declarations p) hp a) -> return_cache s p hp a.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations];intros H v t R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (arg & u & V & Run & ->);exact(IH p _ (H _ V) v u Run).
Qed.
Theorem decoder_return_cache {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->
return_cache s (function_body guestFn__decode_witness_node_body) hp a.
Proof.
intros M P O Fit Away;apply declarations_cache.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cache.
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
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Safe:protected_cell entry a).
{ split;[exists(n2w 0);split;[unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]|].
intro Bad;unfold entry,has_word,empty_mode in Bad;cbn [set_var set_locals locals] in Bad;rewrite !FLOOKUP_UPDATE in Bad;discriminate. }
assert(Go:has_word entry go_key(n2w 1)) by(unfold entry,go_key,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(scan_root_cache _ entry u hp a Rank (proj1 P) Go Safe Fit Away L) as (child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Res in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
End Qz358.

Module Qz359.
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
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Lemma returned_cached_local {F} (s t:state 64 F) key child val:
has_word s key child -> evaluate(panLang.Return(Var Local key),s)=(Some(panSem.Return val),t) -> val=ValWord child /\ t=empty_locals s.
Proof. intros H R;rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;rewrite H in R;destruct(_<=?_) in R;[injection R as <- <-;auto|discriminate]. Qed.
Lemma mpt_wrapper_result {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->return_cache s (function_body guestFn__decode_witness_node_mpt) hp a.
Proof.
intros M P O Fit Away v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(decoder_return_cache entry hp fp sp a M P O Fit Away _ _ Run) as (child & next & Val & Other & Ptr & Rise) end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) as (-> & ->) end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma witness_node_root {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit Away.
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
match type of Run with evaluate(_,?entry)=_=>destruct(mpt_wrapper_result entry hp fp sp a M Ptr Ord Fit Away _ _ Run) as (child & next & Val & Other & Hp & Rise) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Finish) as (-> & ->) end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
End Qz359.

Module Qz35a.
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
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Import lemmas.
Import Qz2b0 Qz7c Qz7e Qz40 Qz42 Qz93 Qz81 Qz2 Qz64.
Definition unwind_finish := match erase_unwind with Dec _ _ _ (Seq p _) => p | _ => panLang.Skip end.
Definition unwind_pop : prog 64 := Assign Local top_key (panLang.Load One (increment top_key (n2w 0))).
Definition unwind_node := panLang.Load One (increment top_key (n2w 8)).
Lemma unwind_code : erase_unwind=Dec (strlit "fnode") One unwind_node (Seq unwind_finish unwind_pop).
Proof. reflexivity. Qed.
End Qz35a.

Module Qz35b.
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
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Import lemmas.
Import Qz2b0 Qz7c Qz7e Qz40 Qz42 Qz93 Qz81 Qz2 Qz64.
Import Qz35a Qzb3 Qz68 Qzf6.
Definition deletion_push_body key := match allocation_tail key erase_step with
| Some p => p | None => panLang.Skip end.

Fixpoint init_fields {F} (orig:state 64 F) q (ws:field_writes) (p:prog 64) :=
match ws,p with
| [],_ => True
| (i,w)::rest,Seq (panLang.Store a e) tail =>
(forall u:state 64 F,locals u=locals orig -> eval u a=Some(ValWord(q+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
init_fields orig q rest tail
| _,_ => False end.

Lemma init_fields_run {F} (orig:state 64 F) q ws p (s t:state 64 F):
init_fields orig q ws p -> locals s=locals orig -> evaluate(p,s)=(None,t) ->
exists u,locals u=locals orig /\ globals u=globals s /\
(forall a,memory u a=written_value q ws a (memory s a)) /\
evaluate(after_stores (List.length ws) p,u)=(None,t).
Proof.
revert p s;induction ws as [|[i w] rest IH];intros p s Check L E.
- exists s;auto.
- destruct p;try contradiction;destruct p1;try contradiction;destruct Check as [H More].
destruct(H s L) as [A V].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (panLang.Store _ _)) in E.
cbn [evaluate_body] in E;rewrite A,V in E;cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct(classical_dec _) in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>destruct(IH p2 st More L E) as (u & Lu & Gu & Other & Tail) end.
exists u;split;[exact Lu|split;[exact Gu|split;[|exact Tail]]].
intro a;rewrite Other;cbn [written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _), (decide _);congruence.
Qed.

Definition delete_ext_writes parent node seg len : field_writes :=
[(0,parent);(8,node);(16,n2w 2);(24,seg);(32,len)].
Definition delete_branch_writes parent node idx : field_writes :=
[(0,parent);(8,node);(16,n2w 3);(32,idx)].

Lemma ext_push_trace {F} (s:state 64 F) q parent node seg len :
has_word s (strlit "fr") q -> has_word s top_key parent -> has_word s (strlit "node") node ->
has_word s (strlit "seg") seg -> has_word s (strlit "sl") len ->
init_fields s q (delete_ext_writes parent node seg len) (deletion_push_body(strlit "fr")).
Proof.
unfold has_word,top_key;intros Q T N S Len.
let prog:=eval hnf in (deletion_push_body(strlit "fr")) in change(init_fields s q (delete_ext_writes parent node seg len) prog).
cbn [init_fields delete_ext_writes];repeat(split;[trace_field|]);exact I.
Qed.
Lemma branch_push_trace {F} (s:state 64 F) q parent node idx :
has_word s (strlit "fr2") q -> has_word s top_key parent -> has_word s (strlit "node") node ->
has_word s (strlit "idx") idx ->
init_fields s q (delete_branch_writes parent node idx) (deletion_push_body(strlit "fr2")).
Proof.
unfold has_word,top_key;intros Q T N I0.
let prog:=eval hnf in (deletion_push_body(strlit "fr2")) in change(init_fields s q (delete_branch_writes parent node idx) prog).
cbn [init_fields delete_branch_writes];repeat(split;[trace_field|]);exact I.
Qed.

Fixpoint assignments_only (p:prog 64) := match p with
| Assign Local _ _ => true | Seq a b => assignments_only a && assignments_only b | _ =>false end.
Lemma assignments_keep_memory {F} p : assignments_only p=true -> forall (s t:state 64 F),
evaluate(p,s)=(None,t) ->memory t=memory s /\ globals t=globals s.
Proof.
induction p;cbn [assignments_only];intros Ok st t E;try discriminate.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ E) as (? & _ & ->);split;reflexivity.
- apply Bool.andb_true_iff in Ok as [A B];destruct(seq_done _ _ _ _ E) as (u & One & Two);destruct(IHp2 B _ _ Two) as [Mt Gt];rewrite Mt,Gt;exact(IHp1 A _ _ One).
Qed.

Definition push_effect {F} (s t:state 64 F) q parent ws :=
globals t=globals s /\ has_word t top_key q /\ memory t q=panSem.Word parent /\
(forall a,memory t a=written_value q ws a (memory s a)).
Lemma push_completed {F} key ws prog tail (s t:state 64 F) q parent:
init_fields s q ws prog -> has_word s key q ->
after_stores (List.length ws) prog=Seq (Assign Local top_key (Var Local key)) tail ->
assignments_only tail=true -> Qz42.framed top_key tail=true ->
List.Forall (fun x:N*word 64=>fst x<dimword 64) ws ->
(forall old,offset_value ws 0 old=panSem.Word parent) ->
evaluate(prog,s)=(None,t) -> push_effect s t q parent ws.
Proof.
intros Trace Q Code Assign Frame Fits Zero Run.
destruct(init_fields_run s q ws prog s t Trace eq_refl Run) as (u & Loc & G & Mem & Tail).
rewrite Code in Tail;destruct(seq_done _ _ _ _ Tail) as (mid & Top & End).
destruct(assignment_state _ _ _ _ Top) as (v & Read & ->).
cbn [eval] in Read;rewrite Loc,Q in Read;injection Read as <-.
destruct(assignments_keep_memory tail Assign _ _ End) as [Mt Gt].
split;[exact(eq_trans Gt G)|].
split;[unfold has_word;rewrite(framed_sound top_key tail Frame _ _ _ End I);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change (memory t=memory u) in Mt;rewrite Mt;split;[|exact Mem].
replace q with (q+n2w 0)%w at 1 by apply(proj1 WORD_ADD_0).
rewrite Mem,read_written_offset;[apply Zero|vm_compute;reflexivity|exact Fits].
Qed.

Theorem ext_push_effect {F} (s t:state 64 F) q parent node seg len :
has_word s (strlit "fr") q -> has_word s top_key parent -> has_word s (strlit "node") node ->
has_word s (strlit "seg") seg -> has_word s (strlit "sl") len ->
evaluate(deletion_push_body(strlit "fr"),s)=(None,t) ->push_effect s t q parent (delete_ext_writes parent node seg len).
Proof.
intros Q T N S L; eapply(push_completed _ _ _ _ s t q parent (ext_push_trace s q parent node seg len Q T N S L) Q eq_refl);
try reflexivity;repeat constructor.
Qed.
Theorem branch_push_effect {F} (s t:state 64 F) q parent node idx :
has_word s (strlit "fr2") q -> has_word s top_key parent -> has_word s (strlit "node") node ->
has_word s (strlit "idx") idx ->
evaluate(deletion_push_body(strlit "fr2"),s)=(None,t) ->push_effect s t q parent (delete_branch_writes parent node idx).
Proof.
intros Q T N I0;eapply(push_completed _ _ _ _ s t q parent (branch_push_trace s q parent node idx Q T N I0) Q eq_refl);
try reflexivity;repeat constructor.
Qed.
End Qz35b.

Module Qz35c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz35b Qz35a Qz65 Qz1 Qz4e Qz68 Qz4a Qz40 Qz5 Qz4d Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition parent_of (frames:list(word 64)) := match frames with q::_=>q|[]=>n2w 0 end.
Fixpoint deletion_stack (m:word 64->word_lab 64) low frames : Prop :=
match frames with
| []=>True
| q::rest=>low<=w2n q /\ q<>n2w 0 /\ m q=panSem.Word(parent_of rest) /\
deletion_stack m (w2n q+40) rest end.

Lemma stack_above m m' frames low :
deletion_stack m low frames -> (forall a,low<=w2n a -> m' a=m a) ->
deletion_stack m' low frames.
Proof.
revert low;induction frames as [|q tail IH];intros low Stack Same;[exact I|].
destruct Stack as (L & NZ & Cell & Rest);cbn [deletion_stack];rewrite Same by exact L.
repeat split;try assumption;apply(IH _ Rest);intros;apply Same;lia.
Qed.

Lemma writes_below ws (q sp a:word 64) old :
List.Forall (fun iw:N*word 64=>fst iw<40) ws ->
w2n q+40<=w2n sp -> w2n sp<=w2n a ->written_value q ws a old=old.
Proof.
intros H Room High;revert old;induction H as [|[i w] tail Fits Rest IH];intro old;[reflexivity|].
cbn [written_value];rewrite IH;destruct(decide _) as [Eq|Ne];[|reflexivity].
subst a;cbn [fst] in Fits;rewrite frame_slot_offset in High by (pose proof(w2n_lt sp);lia);lia.
Qed.

Definition push_key (ext:bool) := if ext then strlit "fr" else strlit "fr2".
Definition allocating_push ext := DecCall (push_key ext) One (strlit "scratch_alloc")
[panLang.Const(n2w 40)] (deletion_push_body(push_key ext)).
Definition push_locals {F} (s:state 64 F) (ext:bool) := (exists node,has_word s (strlit "node") node) /\
if ext then (exists seg len,has_word s (strlit "seg") seg /\ has_word s (strlit "sl") len)
else exists idx,has_word s (strlit "idx") idx.

Lemma initializes_stack {F} ext (s t:state 64 F) q parent :
has_word s (push_key ext) q -> has_word s top_key parent -> push_locals s ext ->
evaluate(deletion_push_body(push_key ext),s)=(None,t) ->
exists ws,push_effect s t q parent ws /\ List.Forall (fun iw:N*word 64=>fst iw<40) ws.
Proof.
intros Q T [[node N] Fields] Run;destruct ext.
- destruct Fields as (seg & len & S & L);eexists;split;[exact(ext_push_effect s t q parent node seg len Q T N S L Run)|repeat constructor].
- destruct Fields as (idx & I0);eexists;split;[exact(branch_push_effect s t q parent node idx Q T N I0 Run)|repeat constructor].
Qed.

Theorem allocated_deletion_stack {F} ext (s t:state 64 F) sp fp frames :
code s=guest_table -> FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) -> 0<w2n fp<=w2n sp ->
has_word s top_key (parent_of frames) -> deletion_stack (memory s) (w2n sp) frames ->
push_locals s ext -> evaluate(allocating_push ext,s)=(None,t) ->
exists q,has_word t top_key q /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\ w2n q+40<=w2n sp /\ deletion_stack (memory t) (w2n q) (q::frames) /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Range Top Stack Fields E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base (n2w 40) sp) in *.
specialize(Room (proj2 Range));change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry (push_key ext) q) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall k w,push_key ext<>k ->has_word s k w ->has_word entry k w).
{ intros k w D H;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
assert(T:has_word entry top_key (parent_of frames)) by (apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as [[n N] F0];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct F0 as (seg & len & S & Sl);exists seg,len;split|destruct F0 as [idx I0];exists idx].
all: apply Other;[discriminate|assumption]. }
destruct(initializes_stack ext entry u q _ Q T Inputs Fill) as (ws & (G & New & Parent & Effect) & Off).
assert(High:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a H;rewrite Effect,writes_below with (sp:=sp) by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity. }
exists q;split;[apply leave_word;[destruct ext;discriminate|exact New]|].
split;[change(globals u=globals s |+ (strlit "scratch_ptr",ValWord q));rewrite G;exact Gl|split;[exact Above|split;[exact Room|split;[|exact High]]]].
change(deletion_stack (memory u) (w2n q) (q::frames));cbn [deletion_stack].
split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0) in Above;lia|split;[exact Parent|]]].
assert(Rest:deletion_stack (memory u) (w2n sp) frames) by (apply(stack_above _ _ _ _ Stack High)).
destruct frames;[exact I|];cbn [deletion_stack] in Rest |- *;destruct Rest as [L0 Rest];split;[lia|exact Rest].
Qed.

Import Qzb3 Qz93 Qz64.
Import lemmas.

Fixpoint scratch_sites (p:prog 64) : list(prog 64) := match p with
| DecCall _ _ f _ body =>
if bool_decide(f=strlit "scratch_alloc") then p::scratch_sites body else scratch_sites body
| Dec _ _ _ body | While _ body=>scratch_sites body
| Seq l r | If _ l r=>scratch_sites l ++ scratch_sites r
| _=>[] end.









Lemma pop_deletion_stack {F} (s t:state 64 F) low q frames :
has_word s top_key q -> deletion_stack (memory s) low (q::frames) ->
evaluate(unwind_pop,s)=(None,t) ->
has_word t top_key (parent_of frames) /\ deletion_stack (memory t) (w2n q+40) frames.
Proof.
intros Top (_ & _ & Cell & Rest) E.
destruct(assignment_state _ _ _ _ E) as (v & Read & ->).
assert(V:v=ValWord(parent_of frames)) by (apply(frame_load_value s q 0 _ v Top);[rewrite(proj1 WORD_ADD_0);exact Cell|exact Read]).
subst v;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Rest].
Qed.
End Qz35c.

Module Qz35d.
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
Import Qz156 Qz67 Qz9f Qz63 Qz4f Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Definition named (k:string) : exp 64:=Var Local(strlit k).
Definition add_locals x y : exp 64:=Op Add [named x;named y].
Lemma add_locals_eval {F} (s:state 64 F) x y a b :
has_word s (strlit x) a -> has_word s (strlit y) b ->
eval s (add_locals x y)=Some(ValWord(a+b)%w).
Proof.
intros A B;cbn [add_locals named eval extra.OPT_MMAP];rewrite A,B.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma followed_copy {F} dst src len tail (s t:state 64 F) v base n :
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 -> w2n base+n<=dimword 64 ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=guest_table /\
unchanged_around_bytes s u (w2n base) n /\ evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D N Fits Room E.
assert(NR:forall (a b:state 64 F) w,evaluate(copy_call dst src len,a)<>(Some(panSem.Return w),b))
by (intros a b w R;exact(falls_through_sound (copy_call dst src len) eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ NR E) as (u & Copy & Rest).
destruct(copy_call_range s u dst src len base n C D N Fits Room Copy) as (L & Keep).
exists u;split;[exact L|split;[exact(Qz86.globals_check_sound _ copy_globals_env (copy_call dst src len) eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)|auto].
Qed.

Theorem concat_frame {F} (s t:state 64 F) hp fp sp a b v :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "al") (n2w a) -> has_word s (strlit "bl") (n2w b) ->
a+b+32<dimword 64 ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=heap_next hp (n2w(a+b)) in
v=ValWord hp /\ arena_pointers t next fp sp /\ ordered_arenas next fp sp /\ w2n hp+a+b<=w2n next /\
unchanged_around_bytes s t (w2n hp) (a+b).
Proof.
intros C P O A B Fit E next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & ptr & allocated & last & Args & L & Run & Copies & ->).
change(extra.OPT_MMAP (eval s) [add_locals "al" "bl"]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite(add_locals_eval _ _ _ _ _ A B),word_add_n2w in Args;injection Args as <-.
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) allocated hp fp sp ptr C P O L Run)
as (-> & Room & Pt & Ot & Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var (strlit "out") (ValWord hp) (set_locals (locals s) allocated)) in *.
assert(H:has_word entry (strlit "out") hp /\ has_word entry (strlit "al") (n2w a) /\ has_word entry (strlit "bl") (n2w b))
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as (HP & Al & Bl).
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C).
pose proof(w2n_lt (heap_next hp (n2w(a+b)))) as Max.
destruct(followed_copy (named "out") (named "a") (named "al") _ entry last v hp a Ce HP Al ltac:(lia) ltac:(lia) Copies)
as (mid & L1 & G1 & C1 & First & Tail).
assert(Hm:has_word mid (strlit "out") hp /\ has_word mid (strlit "al") (n2w a) /\ has_word mid (strlit "bl") (n2w b))
by (unfold has_word;rewrite L1;auto).
destruct Hm as (Hp1 & Al1 & Bl1).
assert(Base:w2n(hp+n2w a)%w=w2n hp+a) by (apply frame_slot_offset;lia).
destruct(followed_copy (add_locals "out" "al") (named "b") (named "bl") _ mid last v _ b C1
(add_locals_eval _ _ _ _ _ Hp1 Al1) Bl1 ltac:(lia) ltac:(rewrite Base;lia) Tail)
as (done0 & L2 & G2 & C2 & Second & Ret).
assert(Hd:has_word done0 (strlit "out") hp) by (unfold has_word;rewrite L2;exact Hp1).
destruct(returned_cached_local done0 last (strlit "out") hp v Hd Ret) as (-> & ->).
split;[reflexivity|split;[change(arena_pointers done0 next fp sp);unfold arena_pointers;rewrite G2,G1;exact Pt|split;[exact Ot|split;[unfold next;lia|]]]].
intros addr Range;change(memory done0 addr=memory s addr).
rewrite Second by (rewrite Base;destruct Range;[left|right];lia).
rewrite First by (destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
Qed.
End Qz35d.

Module Qz35e.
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
Import Qz156 Qz67 Qz9f Qz63 Qz4f Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Lemma guarded_return {F} g p tail (s t:state 64 F) v :
eval s g=Some(ValWord(n2w 1)) -> ends_path p=true ->
evaluate(Seq(If g p panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intros Guard Ends E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ Guard) in E.
destruct(evaluate(p,s)) as [[r|] u] eqn:R;[injection E as -> ->;reflexivity|exfalso;exact(ends_path_sound _ Ends _ _ R)].
Qed.
Lemma skip_guard {F} g p tail (s:state 64 F):
eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)tail,s)=evaluate(tail,s).
Proof.
intro Guard;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(take_false _ _ _ _ Guard),(evaluate_eqn panLang.Skip);reflexivity.
Qed.

Lemma delete_empty_child {F} (s t:state 64 F) v :
has_word s (strlit "nc") (n2w 0) ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\ memory t=memory s /\ globals t=globals s.
Proof.
intros Child E.
pose proof(branch_guard _ _ _ _ Child:(eval s (Cmp Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 1)))) as Guard.
pose proof(guarded_return _ (panLang.Return(panLang.Const(n2w 0))) _ s t v Guard eq_refl E) as R.
rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;destruct(_<=?_) in R;[injection R as <- <-;auto|discriminate].
Qed.

Theorem delete_ext_branch_child {F} (s t:state 64 F) node child v :
has_word s (strlit "node") node -> has_word s (strlit "nc") child -> child<>n2w 0 ->
memory s child=panSem.Word(n2w 3) ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord node /\ globals t=globals s /\ memory t(node+n2w 48)%w=panSem.Word child /\
(forall a,a<>(node+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Node Child NZ Tag E.
assert(G:eval s(Cmp Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold function_body in E;cbn [guestFn__delete_ext_finish body] in E;rewrite(skip_guard _ _ _ s G) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (vck & u & Read & Body & ->).
change(eval s (panLang.Load One (increment (strlit "nc") (n2w 0)))=Some vck) in Read.
cbn [eval] in Read;rewrite(increment_eval s (strlit "nc") child (n2w 0) Child) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as <-.
set(entry:=set_var (strlit "ck") (ValWord(n2w 3)) s) in *.
assert(K:has_word entry (strlit "ck") (n2w 3) /\ has_word entry (strlit "node") node /\ has_word entry (strlit "nc") child)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as (Ck & Nd & Nc).
assert(G3:eval entry(Cmp Equal (Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1))) by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _) _,_)=_=>pose proof(guarded_return _ p _ entry u v G3 eq_refl Body) as R end.
lazymatch type of R with evaluate(Seq ?p _ ,_)=_=>assert(NR:forall (a b:state 64 F) w,evaluate(p,a)<>(Some(panSem.Return w),b)) by
(intros a b w S;exact(falls_through_sound p eq_refl _ _ _ S)) end.
destruct(seq_return_after _ _ _ _ _ NR R) as (z & Write & Ret).
destruct(stored_word entry z _ (Var Local(strlit "nc")) _ _ (increment_eval _ _ _ _ Nd) Nc Write) as (_ & SetChild & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as [L Gs].
assert(Nz:has_word z (strlit "node") node) by (unfold has_word;rewrite L;exact Nd).
destruct(returned_cached_local z u (strlit "node") node v Nz Ret) as (-> & ->).
split;[reflexivity|exact(conj Gs(conj SetChild Other))].
Qed.
End Qz35e.

Module Qz35f.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Lemma leaf_call_fresh {F} (args:list (panSem.v 64)) pc ls rt (s t:state 64 F) hp fp sp v :
lookup_code guest_table (strlit "node_new_leaf") args=Some(pc,(ls,rt)) ->
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->fresh_node s t hp 64 v.
Proof.
assert(D:FLOOKUP guest_table (strlit "node_new_leaf")=Some ([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by (vm_compute;reflexivity).
intros L C P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ Rel];apply bool_decide_spec in Rel.
inversion Rel as [|? a ? ta A R1];subst;clear Rel.
inversion R1 as [|? b ? tb B R2];subst;clear R1.
inversion R2 as [|? c ? tc D0 R3];subst;clear R2.
inversion R3 as [|? d ? td D1 R4];subst;clear R3.
inversion R4;subst;clear R4.
destruct a as [a| | ],b as [b| | ],c as [c| | ],d as [d| | ];try discriminate A;try discriminate B;try discriminate D0;try discriminate D1.
eapply leaf_fresh in E;[exact E|exact C|exact(proj1 P)|exact(proj1(proj2 O))|].
intros key K;cbn [List.map List.In] in K;destruct K as [<-|[<-|[<-|[<-|[]]]]];
cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Definition make_node (extension:bool):=if extension then strlit "node_new_ext" else strlit "node_new_leaf".
Definition node_bytes (extension:bool):N:=if extension then 56 else 64.
Lemma tail_constructor_fresh {F} extension es (s t:state 64 F) hp fp sp v :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(panLang.Call None (make_node extension) es,s)=(Some(panSem.Return v),t) ->
fresh_node s t hp (node_bytes extension) v.
Proof.
intros C P O E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [args|];try discriminate E.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:Run;try discriminate E;destruct r;try discriminate E.
destruct(negb _);try discriminate E;injection E as -> <-;rewrite C in L;destruct extension.
- exact(extension_call_fresh args pc ls rt (dec_clock s) z hp fp sp v L C P O Run).
- exact(leaf_call_fresh args pc ls rt (dec_clock s) z hp fp sp v L C P O Run).
Qed.
Lemma tail_constructor_frame {F} extension es (s t:state 64 F) hp fp sp v :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(panLang.Call None (make_node extension) es,s)=(Some(panSem.Return v),t) ->
exists next,v=ValWord hp /\ w2n hp<=w2n next /\
arena_pointers t next fp sp /\ ordered_arenas next fp sp /\ unchanged_above s t (w2n fp).
Proof.
intros C P O E;pose proof(tail_constructor_fresh _ _ s t hp fp sp v C P O E) as Fresh.
destruct(fresh_node_arenas _ _ _ _ _ _ _ P O Fresh) as [Pt Ot].
destruct Fresh as (V & Room & Ceiling & G & Other);eexists;split;[exact V|split;[|split;[exact Pt|split;[exact Ot|]]]].
- exact(N.le_trans _ _ _ (N.le_add_r _ _) Room).
- intros a H;apply Other;right;destruct O as (_ & _ & Fp & _);change(w2n heap_limit) with scratchStart in Ceiling;lia.
Qed.
End Qz35f.
