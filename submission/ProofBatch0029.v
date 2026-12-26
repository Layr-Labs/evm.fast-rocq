From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0028 ProofBatch0011 ProofBatch0003 ProofBatch0008 ProofBatch0014 ProofBatch0023 ProofBatch0009 ProofBatch0012 ProofBatch0013 ProofBatch0022 ProofBatch0021 ProofBatch0015 ProofBatch0019 ProofBatch0026 ProofBatch0016 ProofBatch0024 ProofBatch0018.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz3a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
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
End Qz3a0.

Module Qz3a1.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c Qzd0.
Import Qz39f Qz39d Qz3a0.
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
End Qz3a1.

Module Qz3a2.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c Qzd0.
Import Qz39f Qz39d Qz3a0.
Import Qz3a1.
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
End Qz3a2.

Module Qz3a3.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c Qzd0.
Import Qz39f Qz39d Qz3a0.
Import Qz3a1.
Import Qz3a2.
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
End Qz3a3.

Module Qz3a4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c Qzd0.
Import Qz39d.
Import Qz3a3 Qz3a1.
Import Qz171 Qzad Qzc1.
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
End Qz3a4.

Module Qz3a5.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzc2 Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c.
Import Qz39d.
Import Qz3a3 Qz3a1.
Import Qz171 Qzad Qzc1.
Import Qz8e Qzdf Qzd0 Qz3a4.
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
End Qz3a5.

Module Qz3a6.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzc2 Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c.
Import Qz39d.
Import Qz3a3 Qz3a1.
Import Qz171 Qzad Qzc1.
Import Qz8e Qzdf Qzd0 Qz3a4.
Import Qz3a5.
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
End Qz3a6.

Module Qz3a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8.
Import Qzb1 Qze9 Qze5 Qzdf Qzb3 Qzac Qz77 Qzad Qz22 Qzbf.
Import Qzea Qze4 Qzd1 Qzd0 Qze0 Qz118 Qzaf Qzb2.
Import Qz171.
Import Qz1d9 Qz3a4.
Import Qz3a6 Qz39d.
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
End Qz3a7.

Module Qz3a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8.
Import Qzb1 Qze9 Qze5 Qzdf Qzb3 Qzac Qz77 Qzad Qz22 Qzbf.
Import Qzea Qze4 Qzd1 Qzd0 Qze0 Qz118 Qzaf Qzb2.
Import Qz171.
Import Qz1d9 Qz3a4.
Import Qz3a6 Qz39d.
Import lemmas.
Import Qz2f3 Qzf3 Qzf5 Qz8a Qz8e Qzcb Qz1d0 Qzc Qzb1.
Definition unwind_finish := match erase_unwind with Dec _ _ _ (Seq p _) => p | _ => panLang.Skip end.
Definition unwind_pop : prog 64 := Assign Local top_key (panLang.Load One (increment top_key (n2w 0))).
Definition unwind_node := panLang.Load One (increment top_key (n2w 8)).
Lemma unwind_code : erase_unwind=Dec (strlit "fnode") One unwind_node (Seq unwind_finish unwind_pop).
Proof. reflexivity. Qed.
End Qz3a8.

Module Qz3a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8.
Import Qzb1 Qze9 Qze5 Qzdf Qzb3 Qzac Qz77 Qzad Qz22 Qzbf.
Import Qzea Qze4 Qzd1 Qzd0 Qze0 Qz118 Qzaf Qzb2.
Import Qz171.
Import Qz1d9 Qz3a4.
Import Qz3a6 Qz39d.
Import lemmas.
Import Qz2f3 Qzf3 Qzf5 Qz8a Qz8e Qzcb Qz1d0 Qzc Qzb1.
Import Qz3a8 Qz102 Qzb4 Qz1da.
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
assignments_only tail=true -> Qz8e.framed top_key tail=true ->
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
End Qz3a9.

Module Qz3aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3a9 Qz3a8 Qzb2 Qzb Qz9a Qzb4 Qz96 Qz8a Qzf Qz99 Qzb0.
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

Import Qz102 Qzcb Qzb1.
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
End Qz3aa.

Module Qz3ab.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz9b Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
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
exists u;split;[exact L|split;[exact(Qzfe.globals_check_sound _ copy_globals_env (copy_call dst src len) eq_refl s u _ C Copy)|]].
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
End Qz3ab.

Module Qz3ac.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz9b Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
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
End Qz3ac.

Module Qz3ad.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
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
End Qz3ad.

Module Qz3ae.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Definition concat_finish := match function_body guestFn__delete_ext_finish with
| Seq _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition child_len : exp 64:=panLang.Load One (increment (strlit "nc")(n2w 40)).
Definition arena_after {F} (s t:state 64 F) (hp fp sp:word 64) :=
exists next,w2n hp<=w2n next /\ arena_pointers t next fp sp /\ ordered_arenas next fp sp /\ unchanged_above s t (w2n fp).

Lemma guarded_tail_constructor {F} (s t:state 64 F) g xs ys v :
evaluate(Seq(If g (panLang.Call None (make_node true) xs) panLang.Skip)
(panLang.Call None (make_node false) ys),s)=(Some(panSem.Return v),t) ->
(evaluate(panLang.Call None (make_node true) xs,s)=(Some(panSem.Return v),t)) \/
(evaluate(panLang.Call None (make_node false) ys,s)=(Some(panSem.Return v),t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None (make_node true) xs,s)) as [[r|] u] eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_)) as [[r|] z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.

Theorem delete_concat_arm {F} (s t:state 64 F) hp fp sp al bl v :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "sl") (n2w al) -> eval s child_len=Some(ValWord(n2w bl)) ->
al+bl+32<dimword 64 -> evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->
arena_after s t hp fp sp.
Proof.
intros C P O A B Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Finish & ->).
change(extra.OPT_MMAP (eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(named "sl")=Some(ValWord(n2w al))) in A;rewrite A,B in Args.
destruct(eval s (named "seg")) as [seg|];try discriminate Args;destruct(eval s (panLang.Load One _)) as [b|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry (strlit "al") (n2w al) /\ has_word entry(strlit "bl")(n2w bl))
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl].
destruct(concat_frame entry z hp fp sp al bl buf C P O Al Bl Fit Cat) as (-> & P1 & O1 & Room & SeparateBytes).
set(h:=heap_next hp (n2w(al+bl))) in *.
destruct(returned_decl _ _ _ _ _ _ _ Finish) as (cl & last & _ & Choose & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st) in Choose end.
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat) C).
destruct(guarded_tail_constructor start last _ _ _ v Choose) as [Ext|Leaf].
all: first [destruct(tail_constructor_frame true _ start last h fp sp v Cs P1 O1 Ext) as (next & _ & Rise & P2 & O2 & High)
|destruct(tail_constructor_frame false _ start last h fp sp v Cs P1 O1 Leaf) as (next & _ & Rise & P2 & O2 & High)].
all: exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;
change(memory last addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);
apply SeparateBytes;right;destruct O1 as (_ & H1 & Fp1 & _);lia.
Qed.
End Qz3ae.

Module Qz3af.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Lemma tail_or_next {F} (s t:state 64 F) g f es p v :
evaluate(Seq(If g (panLang.Call None f es) panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
evaluate(panLang.Call None f es,s)=(Some(panSem.Return v),t) \/ evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None f es,s)) as [[r|] u] eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_)) as [[r|] z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.

Definition collapse_alloc := match function_body guestFn__collapse_branch with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq(If _ (Dec _ _ _ (Dec _ _ _ (Seq _ alloc))) _) _))))))=>alloc
| _=>panLang.Skip end.
Definition collapse_concat := match collapse_alloc with DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition collapse_child_len:exp 64:=panLang.Load One(increment(strlit "child")(n2w 40)).

Lemma collapse_concat_frame {F} (s t:state 64 F) hp fp sp bl v :
code s=guest_table -> arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
eval s collapse_child_len=Some(ValWord(n2w bl)) -> 1+bl+32<dimword 64 ->
evaluate(collapse_concat,s)=(Some(panSem.Return v),t) -> arena_after s t hp fp sp.
Proof.
intros C P O B Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & ->).
change(extra.OPT_MMAP (eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite B in Args.
destruct(eval s (named "nib")) as [seg|];try discriminate Args;destruct(eval s (panLang.Load One _)) as [b|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry (strlit "al") (n2w 1) /\ has_word entry(strlit "bl")(n2w bl))
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl].
destruct(concat_frame entry z hp fp sp 1 bl buf C P O Al Bl Fit Cat) as (-> & P1 & O1 & Room & Bytes).
set(h:=heap_next hp(n2w(1+bl))) in *.
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st) in Choose end.
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat) C).
destruct(tail_or_next start u _ _ _ _ v Choose) as [Leaf|Ext].
all: first [destruct(tail_constructor_frame true _ start u h fp sp v Cs P1 O1 Ext) as (next & _ & Rise & P2 & O2 & High)
|destruct(tail_constructor_frame false _ start u h fp sp v Cs P1 O1 Leaf) as (next & _ & Rise & P2 & O2 & High)].
all: exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;
change(memory u addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);
apply Bytes;right;destruct O1 as (_ & H1 & Fp1 & _);lia.
Qed.
End Qz3af.

Module Qz3b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c0 Qz2bf Qz1d5 Qzc4 Qz1d0 Qz1e3 Qzb Qza8 Qz9c Qz9d Qz12c Qzd Qzf Qz171 Qz1d1 Qz270 Qz2c1 Qz128.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition payload_header_body:=function_body guestFn_payload_header.
Definition byte_prefix (p:prog 64):=match p with Seq(StoreByte _ _) _=>true|_=>false end.
Definition marked_tail mark p:=match prefix_target mark [] p with Some(Seq _ q)=>q|_=>Skip end.
Definition byte_tail:=marked_tail byte_prefix payload_header_body.
Definition byte_command:prog 64:=StoreByte (loc "tmp") (Const(n2w 192)).
Example first_byte_site:prefix_target byte_prefix [] payload_header_body=Some(Seq byte_command byte_tail).
Proof. reflexivity. Qed.
Definition gas_copy offset src:=Store(increment(strlit "h")(n2w offset))(header_load(strlit "pl") src).
Definition before_limit(p:prog 64):=match p with Seq(Store _ (panLang.Load _ (Op _ [_;Const n]))) _=>bool_decide(n=n2w 88)|_=>false end.
Definition copy_tail:=match marked_tail before_limit byte_tail with Seq _ q=>q|_=>Skip end.


Definition withdrawal_alloc(p:prog 64):=match p with Seq (Call(Some(Some(Global,k),None)) _ _) _=>bool_decide(k=strlit "wd_rlp_slices")|_=>false end.


Definition after_alloc:=marked_tail withdrawal_alloc copy_tail.







Import lemmas.
Import Qz1db.
Lemma after_byte_store {F} a b q (s t:state 64 F) ret:
evaluate(Seq(StoreByte a b)q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(StoreByte a b,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(StoreByte a b,s)) as [[out|] u] eqn:B;[|eauto].
intros [= -> _];rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval s a) as [[[x]| |]|],(eval s b) as [[[y]| |]|];try discriminate B.
destruct(mem_store_byte _ _ _ _ _);discriminate B.
Qed.
Definition payload_fields_body:=match payload_header_body with Dec _ _ _ q=>q|_=>Skip end.




Lemma store_byte_locals {F} (s t:state 64 F) a b:evaluate(StoreByte a b,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s a) as [[[x]| |]|],(eval s b) as [[[y]| |]|];try discriminate.
destruct(mem_store_byte _ _ _ _ _);[intros [= <-];reflexivity|discriminate].
Qed.
Lemma local_field_pointer {F} (s:state 64 F) key off v:eval s (header_load key off)=Some(ValWord v) ->
exists ptr,has_word s key ptr /\gas_cell s ptr off=panSem.Word v.
Proof.
intro L;pose proof L as X;unfold header_load in X;cbn [eval] in X.
destruct(eval s (increment key(n2w off))) as [[[k]| |]|] eqn:A;try discriminate X.
destruct(addition_inputs _ _ _ _ A) as (ptr & i & P & _);exists ptr;split;[exact P|].
exact(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) P) L).
Qed.
End Qz3b0.

Module Qz3b1.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz3af Qz3b0.
Import panProps.



Lemma tail_never_normal {F} f es (s t:state 64 F): evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_)) as [[r|] u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End Qz3b1.

Module Qz3b2.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzf3 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Definition collapse_scan := match function_body guestFn__collapse_branch with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition scan_piece := match collapse_scan with While _ p=>p|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp Less (named "i")(panLang.Const(n2w 16)).
Definition idx_bounded {F} (s:state 64 F) :=exists j,j<16 /\ has_word s(strlit "idx")(n2w j).

Lemma collapse_scan_step {F} (s t:state 64 F) i :
i<16 -> has_word s(strlit "i")(n2w i) ->idx_bounded s ->
evaluate(scan_piece,s)=(None,t) ->has_word t(strlit "i")(n2w(i+1)) /\idx_bounded t.
Proof.
intros Small I B E.
pose proof(counter_effect_sound (strlit "i") scan_piece 1 eq_refl s _ I) as Advance;rewrite E in Advance.
cbn [effect_post] in Advance;rewrite word_add_n2w in Advance;split;[exact Advance|].
destruct(seq_done _ _ _ _ E) as (u & Pick & Inc).
assert(Idx:idx_bounded u).
{ destruct(if_or_skip _ _ s u Pick) as [(w & _ & _ & SetIdx)| ->];[|exact B].
destruct(seq_done _ _ _ _ SetIdx) as (z & Count & Save).
destruct(assignment_state _ _ _ _ Count) as (count & _ & ->).
assert(Iz:has_word (set_var(strlit "count")count s)(strlit "i")(n2w i)) by
(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite(assign_from_word _ _ _ _ _ Iz Save).
exists i;split;[exact Small|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
destruct Idx as (j & R & J);exists j;split;[exact R|];unfold has_word in J |- *.
lazymatch type of Inc with evaluate(?p,_)=_ => rewrite(framed_sound (strlit "idx") p eq_refl _ _ _ Inc Logic.I) end;exact J.
Qed.

Theorem collapse_scan_idx {F} (s t:state 64 F) i :
i<=16 -> has_word s(strlit "i")(n2w i) ->idx_bounded s ->
evaluate(collapse_scan,s)=(None,t) ->idx_bounded t.
Proof.
remember (16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Bound I Idx E;change(evaluate(While scan_guard scan_piece,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s scan_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;[injection E as <-;exact Idx|].
assert(Small:i<16).
{ destruct(N.eq_dec i 16) as [->|N];[|lia];unfold scan_guard,named in G;cbn [eval] in G;rewrite I in G;change(Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as <-;discriminate Z. }
destruct(clock s=?0);[discriminate E|];destruct(evaluate(scan_piece,dec_clock s)) as [[r|] mid] eqn:B.
- pose proof(falls_through_sound scan_piece eq_refl _ _ _ B) as Bad;destruct r;contradiction || discriminate E.
- destruct(collapse_scan_step (dec_clock s) mid i Small I Idx B) as (Advance & Next).
exact(IH (16-(i+1)) ltac:(lia) mid t (i+1) eq_refl ltac:(lia) Advance Next E).
Qed.
End Qz3b2.

Module Qz3b3.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzf3 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Fixpoint exits_or_tail (p:prog 64):bool :=match p with
| panLang.Call None _ _|panLang.Return _ =>true
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>exits_or_tail q
| If _ l r=>exits_or_tail l && exits_or_tail r | _=>false end.
Lemma exits_or_tail_sound {F} p : exits_or_tail p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;cbn [exits_or_tail];intros Ok st t E;try discriminate Ok.
- destruct(normal_decl _ _ _ _ _ _ E) as (? & ? & _ & R & _);eapply IHp;eassumption.
- destruct(seq_done _ _ _ _ E) as (? & _ & R);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Ok as [L R];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct o;[discriminate Ok|exact(tail_never_normal _ _ _ _ E)].
- destruct(normal_bind _ _ _ _ _ _ _ E) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & R & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.

Lemma optional_exit {F} g p q (s t:state 64 F) v :
exits_or_tail p=true -> evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t) \/ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s)) as [[r|] u] eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(exits_or_tail_sound p End s u P)].
Qed.

Definition collapse_cases:=match function_body guestFn__collapse_branch with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition collapse_one:=match collapse_cases with Seq _ (Seq (If _ q _) _)=>q|_=>panLang.Skip end.
Definition in_child_slot : exp 64:=Op Add [named "node";panLang.Const(n2w 32);Panop Mul [named "idx";panLang.Const(n2w 8)]].
End Qz3b3.

Module Qz3b4.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz9b Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Definition saved_slot := panLang.Load One (increment top_key (n2w 32)).
Definition delete_child_addr : exp 64 := Op Add [Var Local(strlit "fnode");panLang.Const(n2w 32);Panop Mul [saved_slot;panLang.Const(n2w 8)]].
Definition delete_child_store := panLang.Store delete_child_addr (Var Local(strlit "res")).



Lemma saved_slot_eval {F} (s:state 64 F) frame slot :
has_word s top_key frame ->memaddrs s(frame+n2w 32)%w -> memory s(frame+n2w 32)%w=panSem.Word slot ->
eval s saved_slot=Some(ValWord slot).
Proof.
intros T D Cell;unfold saved_slot;cbn [eval];rewrite(increment_eval _ _ _ _ T).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
End Qz3b4.

Module Qz3b5.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzf3 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Definition result_call f args:prog 64 := panLang.Call (Some(Some(Local,strlit "res"),None)) (strlit f) args.
Definition branch_finish := Seq delete_child_store (result_call "_collapse_branch" [named "fnode"]).
Definition ext_args := [named "fnode";panLang.Load One(increment top_key(n2w 24));saved_slot;named "res"].
Definition ext_finish :=result_call "_delete_ext_finish" ext_args.
Definition frame_kind_guard := Cmp Equal (panLang.Load One(increment top_key(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches : unwind_finish=If frame_kind_guard ext_finish branch_finish.
Proof. reflexivity. Qed.
End Qz3b5.

Module Qz3b6.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Import Qz3b5 Qz1dd.
Import Qzf5 Qzf3 Qz21f Qzf6 Qz77 Qz2ff Qz2f4 Qz2f1 Qz1e Qz6f Qz16 Qz2f3.
Definition frame_credit limit {F} (s:state 64 F):=
1+(limit-N.max scratchStart (local_index s "top"))/40.
End Qz3b6.

Module Qz3b7.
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
Import Qz2c0 Qzc.


Definition tx_field off:=panLang.Load One (Op asm.Add [Var Local(strlit "tx");Const(n2w off)]):exp 64.













Import Qz2c1.



Import alist.
Import Qz311 Qza2 Qz101 Qzed Qza1 Qz209 Qza8.
Definition tx_key:=strlit "tx".
Definition sender_key:=strlit "sender".
End Qz3b7.

Module Qz3b8.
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
Import Qz1c Qz8b Qz96 Qz1e Qzbf Qz171.
Import Parameters SourceSemantics.


Definition token_address:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte token_address)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
















Import alist.
Import Qz2c0 Qza1 Qza2 Qz3b7.
Definition data_site:=match declaration_named (strlit "data_cost") intrinsic_body with Some p=>p|None=>Skip end.
End Qz3b8.

Module Qz3b9.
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
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient intrinsic_body with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.




Definition recipient_tail:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
End Qz3b9.

Module Qz3ba.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz6f Qzeb Qzec Qz27c Qza1 Qz1d1 Qz1d0 Qz1db Qz1d5 Qz1e2 Qz2c4.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Lemma caught_normal_grade {F} f args tag key handler (s t:state 64 F) k:
ends_in_return handler=true ->
let cmd:=Call(Some(None,Some(tag,(key,handler))))f args in
evaluate(cmd,s)=(None,t) ->source_work statement_steps cmd s=Some k ->
exists pc ls sh value mid j,entry_call s f args pc ls sh /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return value),mid) /\
source_work statement_steps pc (set_locals ls (dec_clock s))=Some j /\
memory_globals t=memory_globals mid /\k=statement_steps cmd+j.
Proof.
intros NoFall;cbn zeta;intros Run Work;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite source_work_unfold in Work;cbn [work_layer] in Work;unfold call_work in Work.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate Run].
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:C;[destruct r|];try discriminate Run.
- destruct(negb _) eqn:Good in Run;[discriminate Run|];injection Run as <-.
destruct(source_work statement_steps pc (set_locals ls(dec_clock s))) as [j|] eqn:J;[|discriminate Work].
exists pc,ls,sh,v,mid,j;split;[exists vs;auto|split;[exact C|split;[exact J|split;[reflexivity|]]]].
injection Work as <-;lia.
- destruct(bool_decide _) in Run;[|discriminate Run];destruct(FLOOKUP _ _) in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run];exfalso;eapply(no_fallthrough _ NoFall _ _ Run).
Qed.

Local Lemma declaration_cost {F} key sh e b (s t:state 64 F) k:
evaluate(Dec key sh e b,s)=(None,t) ->source_work statement_steps (Dec key sh e b) s=Some k ->
exists v u j,evaluate(b,set_var key v s)=(None,u) /\source_work statement_steps b (set_var key v s)=Some j /\
memory_globals t=memory_globals u /\k=statement_steps(Dec key sh e b)+j /\child_run (Dec key sh e b) s b (set_var key v s).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(eval s e) as [v|] eqn:V;[|discriminate E];destruct(bool_decide _) eqn:Shape in E,W;[|discriminate E].
set(st:=set_var key v s);change(set_locals(locals s |+ (key,v)) s) with st in *.
destruct(evaluate(b,st)) as [r u] eqn:Run;injection E as -> <-.
rewrite <-source_work_unfold in W;destruct(source_work statement_steps b st) as [j|] eqn:J;[|discriminate].
exists v,u,j;split;[exact Run|split;[exact J|split;[reflexivity|split;[injection W as <-;reflexivity|apply dec_run;[exact V|apply bool_decide_spec in Shape;exact Shape]]]]].
Qed.
Definition snapshot_body:=function_body guestFn_state_snapshot.
Local Lemma snapshot_grade {F} (s t:state 64 F) rv j:evaluate(snapshot_body,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps snapshot_body s=Some j ->memory_globals t=memory_globals s /\j=2.
Proof.
intros E W;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return rv),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(FLOOKUP _ _) in E;[|discriminate E].
destruct(_<=?_) in E;[injection E as _ <-|discriminate E].
unfold snapshot_body in W;rewrite source_work_unfold in W;change(Some 2=Some j) in W;congruence || (injection W as <-;split;reflexivity).
Qed.
Local Lemma snapshot_binding {F} b (s t:state 64 F) k:code s=guest_table ->
let cmd:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[] b in
evaluate(cmd,s)=(None,t) ->source_work statement_steps cmd s=Some k ->
exists (u last:state 64 F) j,code u=guest_table /\memory_globals u=memory_globals s /\evaluate(b,u)=(None,last) /\
source_work statement_steps b u=Some j /\memory_globals t=memory_globals last /\k=3+j /\memaddrs u=memaddrs s /\child_run cmd s b u.
Proof.
intros C;cbn zeta;intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
cbn [OPT_MMAP option.OPTION_BIND] in E,W.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(clock s=?0) eqn:Clk;[discriminate E|];rewrite fix_clock_evaluate in E.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(evaluate(snapshot_body,en)) as [[r|] mid] eqn:S;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Shapes in E,W;[|discriminate E].
set(u:=set_var (strlit "prep_snapshot") v (set_locals(locals s) mid)) in *.
destruct(evaluate(b,u)) as [r last] eqn:End_;injection E as -> <-.
destruct(source_work_total statement_steps snapshot_body en) as [p P];destruct(snapshot_grade _ _ _ _ S P) as (Mem & ->).
destruct(source_work_total statement_steps b u) as [j J];rewrite P,J in W.
exists u,last,j;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ S) C)|split;[exact Mem|split;[exact End_|split;[exact J|split;[reflexivity|split;[injection W as <-;change(1+(2+j)=3+j);lia|split;[exact(proj1(evaluate_invariants _ _ _ _ S))|]]]]]]].
apply Bool.andb_true_iff in Shapes as [Sh Rt];apply bool_decide_spec in Sh;apply bool_decide_spec in Rt.
eapply continuation_run with (body:=snapshot_body) (ls:=ls) (rt:=sh);[exists [];split;[reflexivity|split;[exact L|apply N.eqb_neq,Clk]]|exact S|exact Sh|exact Rt].
Qed.

Definition prep_guard:=match preparation with If g _ _=>g|_=>Const(n2w 0) end.
Definition prep_reservoir_expr:=match preparation with If _ (DecCall _ _ _ _ (Dec _ _ e _)) _=>e|_=>Const(n2w 0) end.
Definition prep_handler:=match preparation with If _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Call(Some(_,Some(_,(_,h)))) _ _)))) _=>h|_=>Skip end.
Definition catch_prepare:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "perr",prep_handler))))(strlit "depth0_prepare")[].
Definition error_binding:=Dec(strlit "perr") One (Const(n2w 0)) catch_prepare.
Definition reservoir_binding:=Dec(strlit "prep_reservoir") One prep_reservoir_expr error_binding.
Definition snapshot_arm:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]reservoir_binding.
Example prep_shape:preparation=If prep_guard snapshot_arm Skip /\ends_in_return prep_handler=true.
Proof. split;reflexivity. Qed.
Definition depth_prepare:=function_body guestFn_depth0_prepare.
Definition prep_base:=statement_steps preparation+3+statement_steps reservoir_binding+statement_steps error_binding+statement_steps catch_prepare.
Definition skipped_cost:=statement_steps preparation+1.
Theorem normal_preparation_mapped_trace {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(preparation,s)=(None,t) ->source_work statement_steps preparation s=Some k ->
(memory_globals t=memory_globals s /\k=skipped_cost) \/
exists (entry finish:state 64 F) value j,code entry=guest_table /\memory_globals entry=memory_globals s /\
evaluate(depth_prepare,entry)=(Some(panSem.Return value),finish) /\source_work statement_steps depth_prepare entry=Some j /\
memory_globals t=memory_globals finish /\k=prep_base+j /\memaddrs entry=memaddrs s /\reached preparation s depth_prepare entry.
Proof.
intros C E W;rewrite(proj1 prep_shape) in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;destruct(eval s prep_guard) as [[[v]| |]|] eqn:G;try discriminate E.
destruct(negb _) eqn:Test.
2:{ rewrite(evaluate_eqn Skip) in E;injection E as <-;left;split;[reflexivity|injection W as <-;reflexivity]. }
rewrite <-source_work_unfold in W;destruct(source_work statement_steps snapshot_arm s) as [a|] eqn:A;[|discriminate W].
injection W as <-;destruct(snapshot_binding reservoir_binding s t a C E A) as (u & last & b & Cu & Mu & Run & B & Mt & -> & Dom & Snap).
destruct(declaration_cost _ _ _ _ _ _ _ Run B) as (v1 & z & c & Run1 & P & Ml & -> & Res).
destruct(declaration_cost _ _ _ _ _ _ _ Run1 P) as (v2 & end_ & d & Run2 & Q & Mz & -> & Err).
destruct(caught_normal_grade _ _ _ _ _ _ _ _ (proj2 prep_shape) Run2 Q)
as (pc & ls & sh & value & mid & j & (vs & Args & Look & Clock) & Call & J & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ Cu Fn Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?en)=_=>right;exists en,mid,value,j end.
split;[exact Cu|split;[exact Mu|split;[exact Call|split;[exact J|split;[etransitivity;[exact Mt|etransitivity;[exact Ml|etransitivity;eassumption]]|]]]]].
split;[change(7+(3+(5+(2+(1+j))))=18+j);lia|split;[exact Dom|]].
assert(Arm:reached preparation s snapshot_arm s).
{ rewrite(proj1 prep_shape);pose proof(branch_run prep_guard snapshot_arm Skip s v G) as Ch;rewrite Test in Ch;eapply reached_child;[apply reached_root|exact Ch]. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Arm|exact Snap]|exact Res]|exact Err]|].
eapply called_run with (rt:=sh);exists vs;auto.
Qed.



Theorem normal_preparation_trace {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(preparation,s)=(None,t) ->source_work statement_steps preparation s=Some k ->
(memory_globals t=memory_globals s /\k=skipped_cost) \/
exists (entry finish:state 64 F) value j,code entry=guest_table /\memory_globals entry=memory_globals s /\
evaluate(depth_prepare,entry)=(Some(panSem.Return value),finish) /\source_work statement_steps depth_prepare entry=Some j /\
memory_globals t=memory_globals finish /\k=prep_base+j.
Proof.
intros C E W;destruct(normal_preparation_mapped_trace _ _ _ C E W) as [Skip|(u & v & value & j & Cu & Mu & Run & Work & Mt & Cost & _)].
- left;exact Skip.
- right;exists u,v,value,j;repeat first [assumption|split].
Qed.
End Qz3ba.

Module Qz3bb.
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
Import Qzf Qzd.
Open Scope N_scope.
Import Qzed Qz258 ProtectedGlobal Qz3ba Qz2c4 Qza1 Qz6f Qzeb.
(** The checker validates each callee before admitting its result as a caller summary. *)
Definition checked_names:=List.map strlit ["trap_with";"alloc";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";
"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";
"u256_is_zero";"u256_fits_word";"u256_lt";"u256_gt";"heap_mark";"bit_length64";
"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";
"rlp_write_header";"rlp_encode_bytes";"heap_release";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";
"rlp_list_header_len";"rlp_encode_list_header";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";
"u256_add_carry";"u256_add";"u256_sub";"fp_reduce";"fp_sqr";"fp_mul";
"fp_add";"u256_bit";"fp_pow";"fp_sqrt";"u256_eq";"fp_neg";
"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"mod_half";"mod_sub";
"modinv_bin";"fn_inv";"mul64x64";"udivmod";"u256_to_digits";"digits_len";
"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";
"u256_mod";"u256_mul_full";"u256_mulmod";"fn_mul";"ec_set_infinity";"max";
"fp_sub";"ec_double";"ec_add_affine";"ec_is_infinity";"fp_inv";"ec_to_affine";
"ec_mul2";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_authority";
"warm_address";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";
"scratch_release";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";
"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";
"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"sk_make";
"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"validate_authorization_checks";"account_exists";
"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"jset";
"acct_copy";"set_account";"acct_is_empty";"htab_item";"htab_del";"jdel";
"destroy_storage";"destroy_account";"modify_state_commit";"set_code";"increment_nonce";"set_delegation";
"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"compute_jumpdests";
"prepare_dispatch"].
Definition key_names:=fmap mlstring bool.
Definition enabled (tab:key_names) f:=match FLOOKUP tab f with Some b=>b|None=>false end.
Definition check_name key (tab:key_names) name:=match FLOOKUP guest_table name with
|Some(_,(p,_))=>tab |+ (name,call_global_check key (enabled tab) p)|None=>tab end.
Definition checked_keys key:=List.fold_left(check_name key)checked_names FEMPTY.
Local Opaque guest_table evaluate.
Lemma check_name_sound {F} key tab name:@global_env key F (enabled tab) ->@global_env key F (enabled(check_name key tab name)).
Proof.
intros Env f;unfold check_name;destruct (FLOOKUP guest_table name) as [[args [p sh]]|] eqn:L;[|exact(Env f)].
unfold enabled at 1;rewrite FLOOKUP_UPDATE;destruct(decide _) as [->|N];[|exact(Env f)].
intros Q vs pc ls rt Look;unfold lookup_code in Look;rewrite L in Look;destruct(_ && _)%bool in Look;
[injection Look as <- _ _|discriminate Look];exact(full_globals_sound key _ Env p Q).
Qed.
Lemma checked_keys_sound {F} key:@global_env key F (enabled(checked_keys key)).
Proof.
unfold checked_keys;apply (Qzed.fold_property (check_name key) (fun tab=>@global_env key F (enabled tab)));[apply check_name_sound|intros f Bad;discriminate Bad].
Qed.
Example depth_frame_keys:
call_global_check (strlit "ev") (enabled(checked_keys(strlit "ev"))) depth_prepare=true /\
call_global_check (strlit "cur_cont") (enabled(checked_keys(strlit "cur_cont"))) depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque checked_keys checked_names depth_prepare.
Lemma normal_preparation_keys {F} (s t:state 64 F):
code s=guest_table ->evaluate(preparation,s)=(None,t) ->
forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key Key;destruct(source_work_total statement_steps preparation s) as (j & J).
destruct(normal_preparation_trace _ _ _ C Run J) as [(MG & _)|(u & v & value & k & Cu & Mu & E & W & Mt & _)].
- injection MG as _ G;rewrite G;reflexivity.
- injection Mu as _ Gu;injection Mt as _ Gt;rewrite Gt,<-Gu.
destruct Key as [->| ->].
+ exact(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) u v _ Cu E).
+ exact(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj2 depth_frame_keys) u v _ Cu E).
Qed.
End Qz3bb.

Module Qz3bc.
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

Definition access_key:=strlit "access_list_cost".
Definition tokens_key:=strlit "tokens_in_access_list".


Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition price_loop:=match recipient_tail with Dec _ _ _ (Dec _ _ _ (Seq (If _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ l))) _) _))=>l|_=>Skip end.
Definition price_row:=match price_loop with While _ b=>b|_=>Skip end.


Definition row_field (p i:word 64):=(p+(i*n2w 24+n2w 16))%w.
Lemma count_address_value {F} (s:state 64 F) p i:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->eval s count_address=Some(ValWord(row_field p i)).
Proof. intros P I;cbn [count_address loc eval OPT_MMAP];rewrite P,I;unfold row_field;reflexivity. Qed.
Lemma priced_row {F} (s t:state 64 F) p i a b:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s access_key(n2w a) ->has_word s tokens_key(n2w b) ->
evaluate(price_row,s)=(None,t) ->exists ns,
sourceBase<=w2n(row_field p i)<heapEnd /\memory s(row_field p i)=panSem.Word ns /\has_word t(strlit "i")(i+n2w 1)%w /\
has_word t access_key(n2w(a+(2900+2000*w2n ns))) /\has_word t tokens_key(n2w(b+(80+128*w2n ns))) /\memory t=memory s.
Proof.
intros M P I A B E;destruct(normal_decl _ _ _ _ _ _ E) as (v & last & V & Body & ->).
change(eval s(panLang.Load One count_address)=Some v) in V;destruct(scalar_load_word _ _ _ V) as (ns & ->).
pose proof(read_cell_word _ _ _ _ (count_address_value _ _ _ P I) V) as Cell.
destruct(loaded_inside false count_address s _ (proj2 M) V) as (addr & Addr & Inside);rewrite(count_address_value _ _ _ P I) in Addr;injection Addr as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Raw & More);destruct(seq_done _ _ _ _ More) as (z & Tok & Advance).
destruct(assignment_state _ _ _ _ Raw) as (v & R & ->);destruct(assignment_state _ _ _ _ Tok) as (w & T & ->).
cbn [eval OPT_MMAP set_var set_locals locals] in R;unfold start in R;cbn [set_var set_locals locals] in R;rewrite !FLOOKUP_UPDATE in R;rewrite A in R.
change(Some(ValWord(n2w a+(n2w 2900+(ns*n2w 2000+n2w 0)))%w)=Some v) in R;injection R as <-.
unfold start in T;cbn [eval OPT_MMAP set_var set_locals locals] in T;rewrite !FLOOKUP_UPDATE in T;rewrite B in T.
change(Some(ValWord(n2w b+(n2w 80+(ns*n2w 128+n2w 0)))%w)=Some w) in T;injection T as <-.
destruct(assignment_state _ _ _ _ Advance) as (x & Inc & ->);unfold start in Inc;cbn [eval OPT_MMAP set_var set_locals locals] in Inc;rewrite !FLOOKUP_UPDATE in Inc;rewrite I in Inc.
change(Some(ValWord(i+(n2w 1+n2w 0))%w)=Some x) in Inc;injection Inc as <-.
exists ns;split;[exact Inside|split;[exact Cell|]];repeat rewrite (proj1 WORD_ADD_0).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|]|split;[apply leave_word;[discriminate|]|reflexivity]];
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
rewrite !N.mul_comm with (m:=w2n ns);rewrite <-!word_add_n2w,<-!word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Inductive counted_rows (m:word 64->word_lab 64) (p:word 64) (limit:N):N->list N->Prop:=
|rows_end:counted_rows m p limit limit []
|rows_next j w ws:j<limit ->sourceBase<=w2n(row_field p(n2w j))<heapEnd ->m(row_field p(n2w j))=panSem.Word w ->
counted_rows m p limit (j+1) ws ->counted_rows m p limit j (w2n w::ws).
Definition slots (ws:list N):=fold_right N.add 0 ws.


























Lemma caller_mark_unique {F} mark q (u:state 64 F) p s:caller_path mark q u p s ->
forall v,caller_path mark q v p s ->u=v.
Proof.
induction 1;intros v0 Path;inversion Path;subst;try congruence;apply IHcaller_path;
repeat match goal with
| A:eval ?s ?e=Some ?x,B:eval ?s ?e=Some ?y |- _=>rewrite A in B;injection B as <-
| A:evaluate(?p,?s)=(?r,?x),B:evaluate(?p,?s)=(?r,?y) |- _=>rewrite A in B;injection B as <-
end;try assumption.
unfold entry_call in *.
repeat match goal with H:exists _,_ |- _=>destruct H as (? & ? & ? & ?) end.
repeat match goal with
| A:OPT_MMAP ?f ?es=Some ?x,B:OPT_MMAP ?f ?es=Some ?y |- _=>rewrite A in B;injection B as <-
| A:lookup_code ?c ?f ?vs=Some _,B:lookup_code ?c ?f ?vs=Some _ |- _=>rewrite A in B;injection B as <- <- ?Hsh
| A:evaluate(?p,?s)=(Some(panSem.Return ?x),?u),B:evaluate(?p,?s)=(Some(panSem.Return ?y),?z) |- _=>rewrite A in B;injection B as <- <-
end;assumption.
Qed.
End Qz3bc.

Module Qz3bd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1d0 Qz137 Qz8e.
Open Scope N_scope.

Import Qz1d1.
Lemma normal_prefix_path {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F),reached root start p s ->
evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(None,last).
Proof.
induction p;intros Q root start st t Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ discriminate E.
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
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
destruct (IHp Q _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.
End Qz3bd.

Module Qz3be.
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
Definition heap_key:=strlit "heap_ptr".
Definition slot_key:=strlit "slots".
Definition slot_count:exp 64:=RField 1(Var Local slot_key).
Definition key_bytes:exp 64:=Panop Mul[slot_count;Const(n2w 32)].
Definition key_tail:=match find_binding(strlit "keys") access_outer with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition keys_bind:=DecCall(strlit "keys")One(strlit "alloc")[key_bytes]key_tail.
Definition copy_keys:=While(Cmp asm.Lower(loc "j")slot_count)access_inner.
Definition finish_record:=match key_tail with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example keys_shape:key_tail=Dec(strlit "j")One(Const(n2w 0))(Seq copy_keys finish_record).
Proof. reflexivity. Qed.
Definition heap_callees:=map strlit ["trap_with";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"scratch_mark";"scratch_release";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"tx_fixed_bytes";"memcpy"].
Definition heap_readers:=fold_left(check_name heap_key)heap_callees FEMPTY.
Lemma heap_readers_sound {F}:@global_env heap_key F (enabled heap_readers).
Proof. unfold heap_readers;apply (fold_property (check_name heap_key)(fun tab=>@global_env heap_key F (enabled tab)));[apply check_name_sound|intros f Bad;discriminate Bad]. Qed.
Example keys_keep_heap:call_global_check heap_key(enabled heap_readers)key_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copied_slot_count {F} (s t:state 64 F) count:
mapped s ->eval s slot_count=Some(ValWord count) ->evaluate(key_tail,s)=(None,t) ->
w2n count<=window_budget 16.
Proof.
intros M Nn E;rewrite keys_shape in E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & [= <-] & Body & _).
destruct(seq_done _ _ _ _ Body) as (z & Loop & _).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
assert(I:has_word start(strlit "j")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Count:eval start slot_count=Some(ValWord count)) by (unfold slot_count,start in *;cbn [eval set_var set_locals locals] in *;rewrite FLOOKUP_UPDATE;exact Nn).
pose proof(completed_descriptor_table slot_key(strlit "j")access_inner start z (n2w 0) count eq_refl eq_refl eq_refl access_inner_inside M I Count Loop) as Bound.
change(w2n(n2w 0:word 64)) with 0 in Bound;unfold descriptor_table_rank in Bound;unfold window_budget.
destruct(eval start(table_address slot_key(strlit "j"))) as [[[w]| |]|];try lia;unfold arena_rank in Bound;rewrite N.add_0_l in Bound;apply (N.le_trans _ _ _ Bound),N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Theorem keys_heap_debit {F} (s t:state 64 F):
mapped s ->evaluate(keys_bind,s)=(None,t) ->
exists count old next,eval s slot_count=Some(ValWord count) /\w2n count<=window_budget 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & L & Call & Body & ->).
cbn [key_bytes OPT_MMAP eval] in Args;fold(eval s slot_count) in Args;destruct(eval s slot_count) as [[[count]| |]|] eqn:Count;try discriminate Args;injection Args as <-.
pose proof(proj1 M) as C;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ val C Size Call) as (old & At & Room & Limit & -> & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Ms:mapped start) by exact(mapped_preserved _ child _ _ Call M).
assert(Nn:eval start slot_count=Some(ValWord count)).
{ unfold slot_count,start in *;cbn [eval set_var set_locals locals] in Count |- *;rewrite FLOOKUP_UPDATE;exact Count. }
pose proof(copied_slot_count _ _ _ Ms Nn Body) as Cap.
pose proof(full_globals_sound heap_key _ (@heap_readers_sound F) key_tail keys_keep_heap start last _ (proj1 Ms) Body) as Kept.
exists count,old,(heap_next old(count*n2w 32)%w);split;[reflexivity|split;[exact Cap|split;[exact At|split;[|split;[exact Limit|]]]]].
- change(FLOOKUP(globals last)heap_key=Some(ValWord(heap_next old(count*n2w 32)%w)));rewrite Kept;change(FLOOKUP(globals mid)heap_key=Some(ValWord(heap_next old(count*n2w 32)%w)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intro Ok;specialize(Room Ok);unfold word_mul in Room;rewrite w2n_n2w in Room;change(w2n(n2w 32:word 64)) with 32 in Room.
rewrite N.mod_small in Room by (change(w2n count<=1944059872) in Cap;change(w2n count*32<2^64);lia);rewrite N.mul_comm;exact Room.
Qed.
Import Qz3bc Qz9c Qz9d.
Lemma same_count_field {F} (a b:state 64 F):
FLOOKUP(locals a)slot_key=FLOOKUP(locals b)slot_key ->eval a slot_count=eval b slot_count.
Proof. intro G;cbn [slot_count eval];rewrite G;reflexivity. Qed.
Lemma write_row_count {F} (s t:state 64 F) p i count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->eval s slot_count=Some(ValWord count) ->
evaluate(finish_record,s)=(None,t) ->memory t(row_field p i)=panSem.Word count.
Proof.
intros P I Count E;destruct(normal_decl _ _ _ _ _ _ E) as (addr & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some addr) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
destruct(seq_done _ _ _ _ Rest) as (u & W & T);destruct(seq_done _ _ _ _ T) as (v & X & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Y & End).
assert(Loc:forall key,FLOOKUP(locals v)key=FLOOKUP(locals(set_var(strlit "rec")(ValWord(indexed_word p i 24))s))key) by
(intro key;rewrite(proj1(store_keeps_bindings _ _ _ _ X)),(proj1(store_keeps_bindings _ _ _ _ W));reflexivity).
assert(Ptr:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Value:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Ptr) Value Y) as (_ & Write & _).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
unfold indexed_word in Write;rewrite <-WORD_ADD_ASSOC in Write;exact Write.
Qed.
Theorem allocated_row_count {F} (s t:state 64 F) p i:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->evaluate(keys_bind,s)=(None,t) ->
exists count old next,eval s slot_count=Some(ValWord count) /\memory t(row_field p i)=panSem.Word count /\w2n count<=window_budget 16 /\
FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(keys_heap_debit _ _ M E) as (count & old & next & Count & Cap & At & Final & Limit & Debit).
exists count,old,next;split;[exact Count|split;[|auto]].
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & _ & _ & _ & Body & ->).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (j & u & _ & More & ->).
destruct(seq_done _ _ _ _ More) as (z & Loop & End).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->Qz8e.framed k copy_keys=true ->
FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(Qz8e.framed_sound k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(write_row_count z u p i count);try exact End.
- unfold has_word;rewrite(Same (strlit "recs") ltac:(discriminate) ltac:(discriminate) eq_refl);exact P.
- unfold has_word;rewrite(Same (strlit "i") ltac:(discriminate) ltac:(discriminate) eq_refl);exact I.
- rewrite(same_count_field z s (Same slot_key ltac:(discriminate) ltac:(discriminate) eq_refl));exact Count.
Qed.
Import Qz3bd.
Example key_row_path:prefix_target(binding_name "keys")[strlit "recs";strlit "i"] access_outer=Some keys_bind.
Proof. reflexivity. Qed.
Theorem decoded_row_allocation {F} (s t:state 64 F) p i:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->evaluate(access_outer,s)=(None,t) ->
exists at_keys count old next,caller_path(binding_name "keys")keys_bind at_keys access_outer s /\
eval at_keys slot_count=Some(ValWord count) /\memory t(row_field p i)=panSem.Word count /\
w2n count<=window_budget 16 /\FLOOKUP(globals at_keys)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\
w2n next<=w2n heap_limit /\(w2n old<=w2n heap_limit ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Pk:has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
destruct(allocated_row_count _ _ _ _ Mk Pk Ik Body) as (count & old & next & Count & Cell & Bound & At & End & Limit & Debit).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (exit & Exit & MG);rewrite E in Exit;injection Exit as <-.
pose proof(f_equal fst MG) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd MG) as G;change(globals t=globals last) in G.
exists k,count,old,next;rewrite Mem,G;repeat split;try assumption.
Qed.
End Qz3be.

Module Qz3bf.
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
Import Qz3bc.








Definition nkey:=strlit "data_n".
End Qz3bf.
