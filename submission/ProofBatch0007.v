From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src.list Require extra.

Module Qze0.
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

Import Qzcd Qzce Qz9b Qzd1.
Import Qzd3 Qzc2 Qzd2 Qz9d Qz9c Qz22 Qzb1.
Import lemmas.
Import Qzdf Qzb3 Qzcb.
Import words.
Open Scope N_scope.

(** Every suspended branch refers to a full branch node below the heap cursor. *)
Definition branch_owner (mem:word 64->word_lab 64) top limit f :=
match f with ExtensionFrame=>True | BranchFrame _=>
exists br,mem (top+n2w 16)%w=Word br /\ w2n br+176<=limit end.
Fixpoint branch_owners (mem:word 64->word_lab 64) (top:word 64) fs limit :=
match fs with []=>True | f::tail=>branch_owner mem top limit f /\
exists prev,mem top=Word prev /\ branch_owners mem prev tail limit end.

Lemma owner_high_unchanged mem mem' lo hi top fs limit limit' :
witness_chain mem lo hi top fs -> branch_owners mem top fs limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a<hi -> mem' a=mem a) -> branch_owners mem' top fs limit'.
Proof.
revert top lo;induction fs as [|f fs IH];intros top lo Ch Owners Cap Le Same;[exact I|].
destruct Ch as (_ & Low & High & _ & prev & Link & Tail).
destruct Owners as (Node & other & Ptr & T);rewrite Link in Ptr;injection Ptr as <-.
split.
- destruct f;[exact I|];destruct Node as (br & Br & Room);exists br;split;[|lia].
rewrite Same;[exact Br|rewrite frame_slot_offset by lia;lia].
- exists prev;split;[rewrite Same by lia;exact Link|].
apply (IH prev (w2n top+88) Tail T Cap Le);intros a [A B];apply Same;lia.
Qed.

Lemma owner_metadata_update mem mem' lo hi top f fs limit limit' off :
off<88 -> off<>0 -> off<>16 -> witness_chain mem lo hi top (f::fs) ->
branch_owners mem top (f::fs) limit -> hi<=dimword 64 -> limit<=limit' ->
(forall a,lo<=w2n a -> a<>(top+n2w off)%w -> mem' a=mem a) ->
branch_owners mem' top (f::fs) limit'.
Proof.
intros Small NZ Diff (_ & Low & High & _ & prev & Link & Chain) (Node & other & Ptr & Rest) Cap Le Same.
rewrite Link in Ptr;injection Ptr as <-.
assert (At:forall i,i<88 -> w2n(top+n2w i)%w=w2n top+i) by (intros i I;rewrite frame_slot_offset by lia;reflexivity).
split.
- destruct f;[exact I|];destruct Node as (br & Br & Room);exists br;split;[|lia];rewrite Same;[exact Br|rewrite At by lia;lia|].
intro H;apply (f_equal w2n) in H;rewrite !At in H by lia;lia.
- exists prev;split.
+ rewrite Same;[exact Link|lia|intro H;apply (f_equal w2n) in H;rewrite At in H by lia;lia].
+ apply (owner_high_unchanged mem mem' (w2n top+88) hi prev fs limit limit' Chain Rest Cap Le).
intros a A;apply Same;[lia|intros ->;rewrite At in A by lia;lia].
Qed.

Theorem resolve_preserves_branch_owners {F} (s t:state 64 F) hp fp sp hi root f fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 2) -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (f::fs) -> branch_owners (memory s) root (f::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists hp' mode,w2n hp<=w2n hp' /\ arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp /\
has_word t top_key root /\ has_word t empty_mode (n2w mode) /\ witness_chain (memory t) (w2n sp) hi root (f::fs) /\
branch_owners (memory t) root (f::fs) (w2n hp') /\ pending_child t mode hp' /\
decoder_rank free (f::fs) mode<decoder_rank free (f::fs) 2.
Proof.
intros M P O Top Mode Cap Chain Owners E.
destruct (resolve_iteration_decreases s t hp fp sp hi root f fs free M P O Top Mode Cap Chain E)
as (hp' & mode & Le & P' & O' & T & M' & Ch & Foot & Child & Rank).
exists hp',mode;split;[exact Le|split;[exact P'|split;[exact O'|split;[exact T|split;[exact M'|split;[exact Ch|split]]]]]].
- apply (owner_metadata_update _ _ _ _ _ _ _ (w2n hp) _ 80 ltac:(lia) ltac:(lia) ltac:(lia) Chain Owners Cap Le Foot).
- auto.
Qed.

Lemma link_branch_owners {F} (s t:state 64 F) addr rhs q top lo hi fs f limit :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
branch_owner (memory s) q limit f -> witness_chain (memory s) lo hi top fs ->
branch_owners (memory s) top fs limit ->
evaluate(Store addr rhs,s)=(None,t) -> branch_owners (memory t) q (f::fs) limit.
Proof.
intros A B Room Lo Cap Node Chain Owners E.
destruct (stored_word s t addr rhs q top A B E) as (_ & Link & Other).
split.
- destruct f;[exact I|destruct Node as (br & N & Fits);exists br;split;[|exact Fits]].
rewrite Other;[exact N|intro Eq;apply (f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia].
- exists top;split;[exact Link|];apply (owner_high_unchanged _ _ lo hi top fs limit limit Chain Owners Cap (N.le_refl _)).
intros a Bounds;apply Other;intros ->;lia.
Qed.

Theorem install_branch_owners {F} (s t:state 64 F) tag q top lo hi fs f limit :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [tag;ValWord q]) ->
has_word s top_key top -> q<>n2w 0 -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> branch_owner (memory s) q limit f ->
witness_chain (memory s) lo hi top fs -> branch_owners (memory s) top fs limit ->
evaluate(install_witness,s)=(None,t) -> branch_owners (memory t) q (f::fs) limit.
Proof.
intros D T nz Room Lo Cap Fields Owner Chain Owners E.
destruct (seq_done _ _ _ _ E) as (u & Link & U);destruct (seq_done _ _ _ _ U) as (v & SetT & V);
destruct (seq_done _ _ _ _ V) as (z & Choose & SetM).
assert (A:eval s (Op asm.Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change (Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (link_branch_owners s u _ (Var Local top_key) q top lo hi fs f limit A T Room Lo Cap Owner Chain Owners Link) as New.
pose proof (link_witness s u _ (Var Local top_key) q top lo hi fs f A T nz Room Lo Cap Fields Chain Link) as Linked.
destruct (store_keeps_bindings _ _ _ _ Link) as [L G].
destruct (assignment_state _ _ _ _ SetT) as (p & P & ->);cbn [eval] in P;rewrite L,D in P;injection P as <-.
set (entry:=set_var _ _ u) in Choose.
assert (Top:has_word entry top_key q) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (select_slot entry z q f Top (proj1 (proj2 (proj2 (proj2 Linked)))) Choose) as ->.
destruct (assignment_state _ _ _ _ SetM) as (mode & _ & ->);exact New.
Qed.
End Qze0.

Module Qze1.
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

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzd6 Qz9b Qzd1.
Import Parameters.
Import Qzd7 Qzd2.
Import Qzdb Qzd9 Qzdd Qz9a Qzb4 Qze0 Qzcb.
Lemma scratch_record_footprint {F} key (s t:state 64 F) hp fp sp out (property:state 64 F->word 64->Prop) :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
(forall (z u:state 64 F) q,let entry:=set_var key (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init key,entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ property u q /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
exists q u,out=built_record q /\ memory t=memory u /\ property u q /\ unchanged_above s t (w2n sp).
Proof.
intros C Ptr Ord Ready E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct (guest_witness_allocation _ _ _ (dec_clock s) z v C L Run) as (sp0 & fp0 & q & S & Fp & _ & Room & -> & Mem & G).
change (FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0)) in S;rewrite (proj2 (proj2 Ptr)) in S;injection S as <-.
change (FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0)) in Fp;rewrite (proj1 (proj2 Ptr)) in Fp;injection Fp as <-.
destruct Ord as (_ & _ & _ & Order & _);specialize (Room Order).
destruct (Ready z u q ltac:(pose proof (w2n_lt sp);lia) Tail) as (Val & Field & Other).
exists q,u;split;[exact Val|split;[reflexivity|split;[exact Field|]]].
intros a Above;change (memory u a=memory s a);rewrite Other by (right;lia);change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Lemma branch_record_owner {F} (s t:state 64 F) hp fp sp top fs br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
new_record t out hp fp sp fs top (BranchFrame 0) /\
exists q,out=built_record q /\ branch_owner (memory t) q (w2n hp) (BranchFrame 0) /\ branch_owners (memory t) top fs (w2n hp).
Proof.
intros C Ptr O Chain Owners Room B A P Narg E;split.
- exact (branch_allocation_site s t hp fp sp top fs br arr p n out C Ptr O Chain B A P Narg E).
- assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 16)%w=Word br /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & _ & High).
split;[exact Val|split;[exact (initialized_branch_pointer entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 16)%w=Word br) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
exists q;split;[exact Val|split;[exists br;rewrite Mem;auto|]].
apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [L _];exact (High a L)].
Qed.

Definition owned_record {F} (t:state 64 F) out hp fp sp fs top f :=
new_record t out hp fp sp fs top f /\
exists q,out=built_record q /\ branch_owner (memory t) q (w2n hp) f /\ branch_owners (memory t) top fs (w2n hp).

Theorem decode_branch_node {F} (s t:state 64 F) hp fp sp top fs arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
owned_record t out (heap_next hp (n2w 176)) fp sp fs top (BranchFrame 0).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
pose proof (fresh_node_keeps_witness_chain input z hp 176 _ (w2n sp) scratchEnd top fs Fresh Floor ltac:(vm_compute;discriminate) Chain) as Live.
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Owners':branch_owners (memory entry) top fs (w2n(heap_next hp(n2w 176)))).
{ eapply (owner_high_unchanged (memory s) (memory entry) (w2n sp) scratchEnd top fs (w2n hp));[exact Chain|exact Owners|vm_compute;discriminate|clear -Room;lia|].
intros addr Range;apply Other;right;clear -Room Limit Floor Range;lia. }
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact (branch_record_owner entry u _ fp sp top fs hp arr p n out C Pt Ot Live Owners' Room B Arr Src Len Frame).
Qed.

Lemma owned_record_same {F} (s t:state 64 F) out hp fp sp fs top f :
globals t=globals s -> memory t=memory s -> owned_record s out hp fp sp fs top f ->
owned_record t out hp fp sp fs top f.
Proof. unfold owned_record,new_record,arena_pointers;intros G M;rewrite G,M;auto. Qed.

Theorem decode_list_record_or_pair {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
owned_record t out (heap_next (heap_next hp (n2w 272)) (n2w 176)) fp sp fs top (BranchFrame 0) \/
exists entry final,slices_frame s entry hp fp sp 2 /\ mapped entry /\
has_word entry (strlit "arr") hp /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
globals t=globals final /\ memory t=memory final /\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct (decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert (Pe:has_word entry (strlit "p") p) by (unfold has_word;rewrite Local by discriminate;exact P).
assert (Ne:has_word entry (strlit "n") n) by (unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)].
- right;exists entry,final;split;[exact Frame|];auto 8.
- left;destruct Frame as (Size & Alloc & Ord & _ & High).
change (w2n hp+272<=w2n(heap_next hp (n2w 272))) in Size.
assert (Live:witness_chain (memory entry) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Bound _];exact (High a Bound)|exact Chain]. }
assert (Keep:branch_owners (memory entry) top fs (w2n(heap_next hp (n2w 272)))).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|clear -Size;lia|intros a [Bound _];exact (High a Bound)]. }
eapply (owned_record_same final t);[exact G|exact Mem|].
exact (decode_branch_node entry final (heap_next hp (n2w 272)) fp sp top fs hp p n out Me Alloc Ord Live Keep Arr Pe Ne Branch).
Qed.
End Qze1.

Module Qze2.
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
Import Qzde Qze1 Qze0 Qzb4.
Lemma extension_record_owner {F} (s t:state 64 F) hp fp sp top fs arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> owned_record t out hp fp sp fs top ExtensionFrame.
Proof.
intros C Ptr O Chain Owners A P Narg Cn E;apply after_mpt_guard in E;[|exact C];split.
- exact (extension_allocation_site s t hp fp sp top fs arr p n np nl flag out C Ptr O Chain A P Narg Cn E).
- assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
destruct (scratch_record_footprint _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E) as (q & u & Val & Mem & _ & High).
exists q;split;[exact Val|split;[exact I|]].
apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [Low _];apply High,Low].
Qed.

Definition decoded_leaf {F} (t:state 64 F) out hp fp sp top fs :=
exists node:word 64,out=panSem.RStruct [ValWord(n2w 0);ValWord node] /\ w2n node+64<=w2n hp /\
arena_pointers t hp fp sp /\ ordered_arenas hp fp sp /\
witness_chain (memory t) (w2n sp) scratchEnd top fs /\ branch_owners (memory t) top fs (w2n hp).
Theorem decode_pair_node {F} (s t:state 64 F) hp fp sp top fs arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(decoded_leaf t out next fp sp top fs \/ owned_record t out next fp sp fs top ExtensionFrame).
Proof.
intros M Ptr O Chain Owners A P Narg E.
destruct (decode_pair_prefix s t hp fp sp arr p n out M Ptr O A P Narg E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert (Ch:witness_chain (memory u) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply High,Low|exact Chain]. }
assert (Own:branch_owners (memory u) top fs (w2n next)).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|exact Rise|intros a [Low _];apply High,Low]. }
destruct (pair_arms u final out Finish) as [Leaf|Ext].
- destruct (decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf) as (Val & Room & Pt & Ot & Kept).
exists (heap_next next (n2w 64));split;[clear -Rise Room;lia|left;exists next].
split;[exact Val|split;[exact Room|split;[unfold arena_pointers;rewrite G;exact Pt|split;[exact Ot|]]]].
rewrite Mem;split.
+ eapply (witness_chain_protected _ (memory u) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply Kept,Low|exact Ch].
+ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n next) _ Ch Own);[vm_compute;discriminate|clear -Room;lia|intros a [Low _];apply Kept,Low].
- exists next;split;[exact Rise|right];eapply (owned_record_same final t);[exact G|exact Mem|].
exact (extension_record_owner u final next fp sp top fs arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Ch Own Au Src Size Cn Ext).
Qed.

Import alignment.
Import lemmas.
Lemma rounded_heap_interval hp (k:N) :
w2n hp+k+7<dimword 64 ->
w2n hp+k<=w2n(heap_next hp(n2w k))<=w2n hp+k+7.
Proof.
intro Fit;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change (w2n(n2w 7:word 64)) with 7;rewrite (N.mod_small k (dimword 64)) by lia;change (7 mod dimword 64) with 7;rewrite (N.mod_small (k+7) (dimword 64)) by lia;rewrite N.mod_small by lia;change (2^3) with 8.
pose proof (N.div_mod (w2n hp+(k+7)) 8 ltac:(discriminate)).
pose proof (N.mod_lt (w2n hp+(k+7)) 8 ltac:(discriminate));lia.
Qed.
Corollary decode_list_node {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\
(decoded_leaf t out next fp sp top fs \/ exists f,owned_record t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct (decode_list_record_or_pair s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)
as [Br|(u & final & Frame & Mu & A & Src & Size & G & Mem & Pair)].
- exists (heap_next (heap_next hp (n2w 272)) (n2w 176));split;[|right;exists (BranchFrame 0);exact Br].
destruct O as (_ & Heap & _);change (w2n hp<=2952790016) in Heap.
pose proof (rounded_heap_interval hp 272 ltac:(change (w2n hp+272+7<18446744073709551616);lia)) as H1.
pose proof (rounded_heap_interval (heap_next hp(n2w 272)) 176 ltac:(change (w2n(heap_next hp(n2w 272))+176+7<18446744073709551616);lia)) as H2;lia.
- destruct Frame as (Room & Pu & Ou & _ & High).
change (w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
assert (Ch:witness_chain (memory u) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [Low _];apply High,Low|exact Chain]. }
assert (Own:branch_owners (memory u) top fs (w2n(heap_next hp (n2w 32)))).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a [Low _];apply High,Low]. }
destruct (decode_pair_node u final (heap_next hp (n2w 32)) fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)
as (next & Rise & [Leaf|Ext]).
+ exists next;split;[clear -Rise Room;lia|left];unfold decoded_leaf,arena_pointers in *;rewrite G,Mem;exact Leaf.
+ exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame];exact (owned_record_same final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
End Qze2.

Module Qze3.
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
Lemma full_framed {F} : @frame_call F (strlit "rlp_decode_fully").
Proof. eapply frame_entry;[apply full_lookup|];unfold function_body;cbn [guestFn_rlp_decode_fully body];rlp_frame_effect (@item_framed F). Qed.

Definition empty_or_list (g test:exp 64) :=
Seq (If g (Seq (If test (panLang.Return (panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0)])) panLang.Skip)
(panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])) panLang.Skip) list_site.
Definition null_child : panSem.v 64 := panSem.RStruct [ValWord(n2w 0);ValWord(n2w 0)].
Lemma before_list {F} g test (s t:state 64 F) out :
code s=guest_table -> evaluate(empty_or_list g test,s)=(Some(panSem.Return out),t) ->
(out=null_child /\ t=empty_locals s) \/ evaluate(list_site,s)=(Some(panSem.Return out),t).
Proof.
intros C E;unfold empty_or_list in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s test) as [[[w2]| | ]|];try discriminate E;destruct (negb _).
+ rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in E.
match type of E with context [if ?cond then _ else _]=>destruct cond end;[injection E as <- <-;left;split;reflexivity|discriminate E].
+ rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
destruct (evaluate(panLang.Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s)) as [[r|] u] eqn:Bad;[injection E as -> ->|];exfalso;exact (mpt_fail_cannot_finish _ _ _ _ C Bad I).
- rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;right;exact E.
Qed.

Definition decode_step_result {F} (t:state 64 F) out hp fp sp top fs :=
(out=null_child /\ arena_pointers t hp fp sp /\ ordered_arenas hp fp sp /\
witness_chain (memory t) (w2n sp) scratchEnd top fs /\ branch_owners (memory t) top fs (w2n hp)) \/
decoded_leaf t out hp fp sp top fs \/ exists f,owned_record t out hp fp sp fs top f.

Theorem decode_step_state {F} (s t:state 64 F) hp fp sp top fs p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ decode_step_result t out next fp sp top fs.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
assert (Ch:witness_chain (memory body_entry) (w2n sp) scratchEnd top fs).
{ eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];apply High,B|exact Chain]. }
assert (Own:branch_owners (memory body_entry) top fs (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) scratchEnd top fs (w2n hp) _ Chain Owners);[vm_compute;discriminate|lia|intros a [B _];apply High,B]. }
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct (decode_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own (proj1 Src) (proj2 Src) List) as (next & Rise & Result).
exists next;split;[exact Rise|right];exact Result.
Qed.

Corollary decode_step_call {F} args pc ls rt (s t:state 64 F) hp fp sp top fs out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
witness_chain (memory s) (w2n sp) scratchEnd top fs -> branch_owners (memory s) top fs (w2n hp) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists next,w2n hp<=w2n next /\ decode_step_result t out next fp sp top fs.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_state _ _ hp fp sp top fs p n out) in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qze3.

Module Qze4.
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
Definition decode_arm := match snd witness_loop with If _ p _ => p | _=>panLang.Skip end.
Definition decode_tail := match decode_arm with DecCall _ _ _ _ q=>q | _=>panLang.Skip end.
Lemma enter_decode {F} (s:state 64 F) : has_word s empty_mode (n2w 1) ->
evaluate(snd witness_loop,s)=evaluate(decode_arm,s).
Proof. intro M;apply take_true;rewrite (branch_guard _ _ _ _ M);reflexivity. Qed.

Lemma child_decode_tail {F} (s t:state 64 F) child :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [ValWord(n2w 0);ValWord child]) ->
evaluate(decode_tail,s)=(None,t) ->
t=set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) s).
Proof.
intros D E;unfold decode_tail,decode_arm in E.
match type of E with evaluate(?p,s)=_=>change p with (If (Cmp Equal (RField 0 (Var Local (strlit "d"))) (panLang.Const(n2w 0)))
(Seq (Assign Local (strlit "result") (RField 1 (Var Local (strlit "d")))) (Assign Local empty_mode (panLang.Const(n2w 0)))) install_witness) in E end.
rewrite take_true in E by (cbn [eval];rewrite D;reflexivity).
destruct (seq_done _ _ _ _ E) as (u & First & Second).
destruct (assignment_state _ _ _ _ First) as (v & Read & ->);cbn [eval] in Read;rewrite D in Read;injection Read as <-.
destruct (assignment_state _ _ _ _ Second) as (v & [= <-] & ->);reflexivity.
Qed.

Lemma record_decode_tail {F} (s t:state 64 F) q :
FLOOKUP (locals s) (strlit "d")=Some(built_record q) ->
evaluate(decode_tail,s)=(None,t) -> evaluate(install_witness,s)=(None,t).
Proof.
intros D E;unfold decode_tail,decode_arm in E.
match type of E with evaluate(?p,s)=_=>change p with (If (Cmp Equal (RField 0 (Var Local (strlit "d"))) (panLang.Const(n2w 0)))
(Seq (Assign Local (strlit "result") (RField 1 (Var Local (strlit "d")))) (Assign Local empty_mode (panLang.Const(n2w 0)))) install_witness) in E end.
rewrite take_false in E by (cbn [eval];rewrite D;reflexivity);exact E.
Qed.

Theorem decode_iteration_decreases {F} (s t:state 64 F) hp fp sp root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 1) ->
witness_chain (memory s) (w2n sp) scratchEnd root fs -> branch_owners (memory s) root fs (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
arena_pointers t hp' fp sp' /\ ordered_arenas hp' fp sp' /\ has_word t top_key root' /\
has_word t empty_mode (n2w mode) /\ witness_chain (memory t) (w2n sp') scratchEnd root' fs' /\
branch_owners (memory t) root' fs' (w2n hp') /\
((mode=2 /\ fs'<>[]) \/ pending_child t mode hp') /\
decoder_rank (w2n sp'-w2n fp) fs' mode < decoder_rank (w2n sp-w2n fp) fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with |- ?goal => assert (Child:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] -> w2n child+32<=w2n next ->
arena_pointers z next fp sp -> ordered_arenas next fp sp ->
witness_chain (memory z) (w2n sp) scratchEnd root fs -> branch_owners (memory z) root fs (w2n next) -> goal) end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof (child_decode_tail entry u child D Tail) as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert (Done:forall k w,strlit "d"<>k -> has_word (set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) entry)) k w ->
has_word (leave_local s (set_var empty_mode (ValWord(n2w 0)) (set_var (strlit "result") (ValWord child) entry)) (strlit "d")) k w)
by (intros;apply leave_word;assumption).
split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold decoder_rank;lia. }
destruct Post as [(Val & Pt & Ot & Ch & Own)|[(child & Val & Room & Pt & Ot & Ch & Own)|(f & New & q0 & V0 & Owner & Own)]].
- apply (Child (n2w 0) Val);try assumption;change (32<=w2n next);destruct Ot as (Floor & _);change (2701131776<=w2n next) in Floor;lia.
- apply (Child child Val);try assumption;lia.
- destruct New as (q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in V0;injection V0 as <-;rewrite Val in D.
pose proof (record_decode_tail entry u q D Tail) as Install.
assert (Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct (install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as (Live & Top' & Mode' & Slot & G & Rank).
pose proof (install_branch_owners entry u (ValWord(n2w 1)) q root (w2n sp) scratchEnd fs f (w2n next) D T NZ Room Lim ltac:(vm_compute;discriminate) Fields Owner Ch Own Install) as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change (arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact Rank]]]]].
Qed.
End Qze4.

Module Qze5.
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

Lemma finished_frame_footprint {F} key (s t:state 64 F) root node prev lo :
has_word s key node -> has_word s top_key root -> memory s root=Word prev ->
w2n node+24<=lo -> lo<=w2n root ->
evaluate(finish_node_fields key,s)=(None,t) ->
has_word t top_key prev /\ unchanged_above s t lo.
Proof.
intros N T Link Room Low E;destruct (seq_done _ _ _ _ E) as (u & First & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Second & Pop).
destruct (copy_frame_field_effect key 8 48 s u node root N T First) as (L1 & _ & _ & O1).
assert (U:forall k w,has_word s k w -> has_word u k w) by (intros k w H;unfold has_word;rewrite L1;exact H).
destruct (copy_frame_field_effect key 16 56 u v node root (U _ _ N) (U _ _ T) Second) as (L2 & _ & _ & O2).
assert (High:unchanged_above s v lo).
{ intros a Bound;rewrite O2,O1;try reflexivity;intro Eq;subst a;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt root);lia);lia. }
destruct (seq_done _ _ _ _ Pop) as (z & Read & Write).
assert (Tv:has_word v top_key root) by (unfold has_word;rewrite L2,L1;exact T).
assert (Saved:memory v (root+n2w 0)%w=Word prev) by (rewrite (proj1 WORD_ADD_0),High by exact Low;exact Link).
pose proof (restore_slot_state v z top_key 0 root prev Tv Saved Read) as ->.
destruct (assignment_state _ _ _ _ Write) as (value & _ & ->).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact High].
Qed.

Lemma extension_resume_footprint {F} (s t:state 64 F) hp fp sp root prev :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> memory s root=Word prev -> w2n sp<=w2n root ->
evaluate(resume_extension,s)=(None,t) ->
has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M Ptr O Top Link Low E.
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
assert (Floor:w2n heap_limit<=w2n sp).
{ change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & low & ok & _);lia. }

destruct Fresh as (-> & Room & Ceiling & _ & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Keys:has_word entry (strlit "ex") hp /\ has_word entry top_key root).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert (High:unchanged_above s entry (w2n sp)).
{ intros a Bound;change (memory alloc a=memory s a);rewrite Outside by (right;clear -Room Ceiling Floor Bound;lia);reflexivity. }
destruct (finished_frame_footprint (strlit "ex") entry y root hp prev (w2n sp) (proj1 Keys) (proj2 Keys)
ltac:(rewrite High by exact Low;exact Link) ltac:(clear -Room Ceiling Floor;lia) Low Tail) as (Ty & Above).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Ty]]|].
intros a Bound;change (memory y a=memory s a);rewrite Above,High by exact Bound;reflexivity.
Qed.

Theorem extension_iteration_owners {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
branch_owners (memory s) root (ExtensionFrame::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
forall prev,has_word t top_key prev ->
branch_owners (memory t) prev fs (w2n(heap_next hp (n2w 56))).
Proof.
intros M Ptr O Top R Md Safe Cap Chain Owners E prev End.
pose proof (extension_iteration_decreases s t hp fp sp hi root rv fs 0 M Ptr O Top R Md Safe Cap Chain E) as (result & _ & _ & _ & _ & _ & Room & _).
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
destruct Owners as (_ & other & Other & Own);rewrite Link in Other;injection Other as <-.
assert (Saved:memory z root=Word old) by (rewrite Above by exact Low;exact Link).
destruct (extension_resume_footprint z u hp fp sp root old (mapped_preserved _ _ _ _ Update M) Pz O Tz Saved Low Run) as (Tu & H).
assert (Prev:has_word (leave_local s u (strlit "hash")) top_key old) by (apply leave_word;[discriminate|exact Tu]).
unfold has_word in Prev,End;rewrite Prev in End;injection End as <-.
apply (owner_high_unchanged (memory s) (memory u) (w2n root+88) hi old fs (w2n hp) _ Ch Own Cap);[clear -Room;lia|].
intros a [Lw Up];rewrite H,Above by lia;reflexivity.
Qed.
End Qze5.

Module Qze6.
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
Lemma last_value_footprint {F} (s t:state 64 F) br root prev lo ptr len tag total :
code s=guest_table -> has_word s top_key root -> memory s root=Word prev -> lo<=w2n root ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo ->
evaluate(last_branch_tail,s)=(None,t) -> has_word t top_key prev /\ unchanged_above s t lo.
Proof.
intros Code Top Link Low Bind Room E.
destruct (Qz8a.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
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
assert (LinkU:memory u root=Word prev) by (rewrite Other by lia;exact Link).
destruct (finished_frame_footprint branch_node_key u z root br prev lo Br T LinkU ltac:(lia) Low Save) as (Tz & High).
split;[apply leave_word;[discriminate|exact Tz]|intros a Bound;change (memory z a=memory s a);rewrite High,Other by lia;reflexivity].
Qed.

Lemma last_slot_footprint {F} (s t:state 64 F) hp fp sp hi br root prev fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) -> has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & _ & High) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.

assert (Low:w2n sp<=w2n root) by exact (proj1 (proj2 Chain)).
assert (LinkZ:memory after root=Word prev) by (change (memory z root=Word prev);rewrite High by exact Low;exact Link).
destruct (last_value_footprint after y br root prev (w2n sp) ptr len _ _ Cz
(Local top_key root ltac:(discriminate) ltac:(discriminate) T) LinkZ Low Bind Room Rest) as (Ty & Kept).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Ty]]|].
intros a A0;change (memory y a=memory s a);rewrite Kept by exact A0;apply High,A0.
Qed.
End Qze6.

Module Qze7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Fixpoint slot_advance_site (p:prog 64) : option (prog 64) :=
match p with
| If (Cmp Less (Var Local name) (Const limit)) yes no=>
if bool_decide(name=strlit "i" /\ limit=n2w 16) then Some yes else
match slot_advance_site yes with Some r=>Some r|None=>slot_advance_site no end
| Seq l r|If _ l r=>match slot_advance_site l with Some q=>Some q|None=>slot_advance_site r end
| Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>slot_advance_site q
| _=>None end.
End Qze7.

Module Qze8.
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
Lemma occupancy_owners {F} (s t:state 64 F) root lo hi f fs limit guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
branch_owners (memory s) root (f::fs) limit ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
branch_owners (memory t) root (f::fs) limit.
Proof.
intros Top Bound Chain Owners Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
apply (owner_metadata_update (memory s) (memory t) lo hi root f fs limit limit 40);try assumption;try lia;auto.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Owners.
Qed.

Lemma advance_cursor_owners {F} (s t:state 64 F) root lo hi slot fs limit :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) limit ->
evaluate(advance_branch,s)=(None,t) -> branch_owners (memory t) root (BranchFrame (slot+1)::fs) limit.
Proof.
intros Small Top Index Cap Chain Owners Run.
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
change (branch_owners (memory v) root (BranchFrame slot::fs) limit).
apply (owner_metadata_update (memory u) (memory v) lo hi root (BranchFrame slot) fs limit limit 32);try assumption;try lia;auto.
Qed.

Lemma last_cursor_owners {F} (s t:state 64 F) hp fp sp hi br root fs limit :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
branch_owners (memory s) root (BranchFrame 15::fs) limit ->
evaluate(advance_branch,s)=(None,t) -> exists prev,has_word t top_key prev /\ branch_owners (memory t) prev fs limit.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain Owners E.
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

destruct Owners as (_ & prev & Link & Own).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Chain Test) as (Prev & High).
exists prev;split;[exact Prev|].
destruct Chain as (_ & Low & Hi & _ & other & Saved & Ch);rewrite Link in Saved;injection Saved as <-.
apply (owner_high_unchanged (memory s) (memory t) (w2n root+88) hi prev fs limit limit Ch Own Cap);[lia|].
intros a [L U];apply High;lia.
Qed.
End Qze8.

Module Qze9.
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
Import Qze8.
Definition frames_after_cursor slot fs := if slot <? 15 then BranchFrame (slot+1)::fs else fs.
Definition owners_after_cursor {F} (s:state 64 F) slot fs limit :=
exists top,has_word s top_key top /\ branch_owners (memory s) top (frames_after_cursor slot fs) limit.

Lemma branch_updates_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(branch_updates,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain Owners E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Ou:branch_owners (memory u) root (BranchFrame slot::fs) (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) hi root _ _ _ Chain Owners Cap);[lia|intros a [B _];apply High,B]. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_owners u v root (w2n sp) hi _ fs (w2n hp) _ Tu Cap Cu Ou Occ) as Ov.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
unfold owners_after_cursor,frames_after_cursor;destruct (N.ltb_spec slot 15) as [Small|Last].
- exists root;split.
+ exact (proj1 (advance_witness_state v t root (w2n sp) hi slot fs 0 Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor)).
+ exact (advance_cursor_owners v t root (w2n sp) hi slot fs _ Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Ov Cursor).
- assert (slot=15) by lia;subst slot.
apply (last_cursor_owners v t hp fp sp hi br root fs);try assumption;try (apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P.
Qed.
Lemma resume_branch_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(resume_branch,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain Owners E.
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

destruct (branch_updates_owners entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Owners Updates) as (endtop & End & Own).
exists endtop;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact End]]|exact Own].
Qed.

Theorem branch_iteration_owners {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
branch_owners (memory s) root (BranchFrame slot::fs) (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) -> owners_after_cursor t slot fs (w2n hp).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain Owners E.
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

assert (Oz:branch_owners (memory z) root (BranchFrame slot::fs) (w2n hp)).
{ apply (owner_high_unchanged _ _ (w2n sp) hi root _ _ _ Chain Owners Cap);[lia|intros a [B _];apply Above,B]. }
destruct (resume_branch_owners z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Oz Run) as (endtop & End & Own).
exists endtop;split;[apply leave_word;[discriminate|exact End]|exact Own].
Qed.
End Qze9.

Module Qzea.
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
Import Qzd0 Qzb1 Qze4 Qze9 Qze5 Qzdf Qzb2 Qzb3 Qzac Qze0 Qz77 Qzad Qz22 Qzbf.
Fixpoint body_without_continue (p:prog 64) := match p with
| Seq a b | If _ a b => body_without_continue a && body_without_continue b
| Dec _ _ _ b | DecCall _ _ _ _ b => body_without_continue b
| _=>no_loop_control p || ordinary_code p end.
Lemma without_continue_sound {F} p : body_without_continue p=true ->
forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [body_without_continue];intros Good st t E;
try solve [apply Bool.orb_true_iff in Good as [A|A];[exact (no_continue _ A _ _ E)|exact (ordinary_code_sound _ A _ _ _ E)]].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E];destruct (evaluate(p,_)) as [o u] eqn:L;injection E as -> _;exact (IHp Good _ _ L).
- apply Bool.andb_true_iff in Good as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> ->;exact (IHp1 A _ _ L)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in Good as [A B];destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u];[destruct r|];try discriminate E;destruct (_ && _)%bool;[|discriminate E].
destruct (evaluate(p,_)) as [o z] eqn:B;injection E as -> _;exact (IHp Good _ _ B).
Qed.
Lemma witness_no_continue {F} (s t:state 64 F) : evaluate(snd witness_loop,s)<>(Some panSem.Continue,t).
Proof. apply without_continue_sound;vm_compute;reflexivity. Qed.

Definition live_mode {F} (s:state 64 F) hp fs mode :=
((mode=2 /\ fs<>@nil witness_frame) \/ pending_child s mode hp).
Definition witness_configuration {F} (s:state 64 F) hp fp sp root fs mode :=
mapped s /\ arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\
has_word s top_key root /\ has_word s empty_mode (n2w mode) /\
witness_chain (memory s) (w2n sp) scratchEnd root fs /\ branch_owners (memory s) root fs (w2n hp) /\
live_mode s hp fs mode.
Definition witness_ranked {F} (s:state 64 F) rank :=
(rank=0 /\ has_word s go_key (n2w 0)) \/
exists hp fp sp root fs mode,witness_configuration s hp fp sp root fs mode /\
rank=decoder_rank (w2n sp-w2n fp) fs mode.

Lemma returning_branch_mode {F} (s t:state 64 F) hp fp sp root rv slot fs :
witness_configuration s hp fp sp root (BranchFrame slot::fs) 0 ->
has_word s (strlit "result") rv -> w2n rv+32<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists rank,rank<decoder_rank (w2n sp-w2n fp) (BranchFrame slot::fs) 0 /\ witness_ranked t rank.
Proof.
intros (M & P & O & Top & Md & Ch & Own & _) Child Bound Run.
destruct (proj1 Own) as (br & Br & Room).
assert (Space:w2n hp<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
destruct (branch_iteration_decreases s t hp fp sp scratchEnd br root rv slot fs (w2n sp-w2n fp)
M P O Top Child Md Br ltac:(lia) ltac:(lia) Cap Ch Run) as (newtop & frames & mode & T & Mode & Pt & Live & Rank & Cases).
destruct (branch_iteration_owners s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia) ltac:(lia) Cap Ch Own Run) as (owner & H & Kept).
unfold has_word in H;rewrite T in H;injection H as <-.
exists (decoder_rank (w2n sp-w2n fp) frames mode);split;[exact Rank|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
split;[exact (mapped_preserved _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold frames_after_cursor in Kept;destruct Cases as [(Lt & _ & -> & ->)|(-> & Result & -> & ->)].
- rewrite (proj2 (N.ltb_lt _ _) Lt) in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma witness_body_progress {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode -> evaluate(snd witness_loop,s)=(None,t) ->
exists rank,rank<decoder_rank (w2n sp-w2n fp) fs mode /\ witness_ranked t rank.
Proof.
intros Config Run;pose proof Config as (M & P & O & Top & Md & Ch & Own & Kind).
assert (Mt:mapped t) by exact (mapped_preserved _ _ _ _ Run M).
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
destruct Kind as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct (resolve_preserves_branch_owners s t hp fp sp scratchEnd root f fs (w2n sp-w2n fp) M P O Top Md Cap Ch Own Run)
as (next & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Pending & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split];right;exact Pending.
- destruct fs as [|f fs].
+ change (root=n2w 0) in Ch;subst root;rewrite (empty_witness_body s Md Top) in Run.
destruct (assignment_state _ _ _ _ Run) as (w & [= <-] & ->).
exists 0;split;[unfold decoder_rank;lia|left;split;[reflexivity|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+ destruct f as [|slot];[|exact (returning_branch_mode s t hp fp sp root child slot fs Config Res Room Run)].
assert (Safe:w2n child+32<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
destruct (extension_iteration_decreases s t hp fp sp scratchEnd root child fs (w2n sp-w2n fp)
M P O Top Res Md Safe Cap Ch Run) as (prev & T & R & Mode & Pt & Ot & Size & Ct & Rank).
pose proof (extension_iteration_owners s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T) as Kept.
eexists;split;[exact Rank|right;exists (heap_next hp (n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct (decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)
as (next & sp' & top & fs' & mode & _ & Pt & Ot & T & Mode & Ct & Ow & Next & Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold witness_configuration;repeat first [assumption|split].
Qed.

Theorem witness_scan_rank_budget {F} (s:state 64 F) rank :
witness_ranked s rank -> budget_at s witness_scan ((1+witness_iteration_ticks)*rank).
Proof.
intros Start r t Run Good;refine (ranked_while _ _ witness_ranked (1+witness_iteration_ticks) _ rank s r t Start Run Good).
intros z n v res u I Guard NZ Clock Body Nt.
destruct I as [(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change (eval z (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- pose proof (witness_iteration_budget (dec_clock z) res u (proj1 Config) Body Nt) as Charge.
cbn [dec_clock set_clock clock] in Charge;split;[lia|].
destruct res as [exit|].
+ destruct exit;try (unfold decoder_rank;lia);exfalso;exact (witness_no_continue _ _ Body).
+ exact (witness_body_progress (dec_clock z) u hp fp sp root frames mode Config Body).
Qed.

Definition ordered_witness_ticks := (1+witness_iteration_ticks)*(scratchEnd-scratchStart+2).
Theorem ordered_witness_entry {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
after_declarations s (function_body guestFn__decode_witness_node_body) (fun u=>budget_at u witness_scan ordered_witness_ticks).
Proof.
intros M P O;cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- budget_at ?st _ _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t E Nt;pose proof (witness_scan_rank_budget entry _ Rank _ _ E Nt) as Price.
assert (Bound:decoder_rank (w2n sp-w2n fp) [] 1 <= scratchEnd-scratchStart+2).
{ unfold decoder_rank;cbn [chain_work];destruct O as (_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];apply N.add_le_mono_r,N.mul_le_mono_l,Bound.
Qed.
End Qzea.

Module Qzeb.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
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
End Qzeb.

Module Qzec.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzeb.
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
End Qzec.

Module Qzed.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qz1e Qzaf Qzc1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition arena_effect {F} p := forall (s t:state 64 F) r,mapped s -> guest_arenas s ->
evaluate(p,s)=(r,t) -> successful r -> guest_arenas t.
Definition arena_call_effect {F} f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> guest_arenas s -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> guest_arenas t.
Definition arena_env {F} allow := forall f,allow f=true -> @arena_call_effect F f.
Import finite_map.
Import string.

Definition safe_destination (k:varkind) (key:varname) :=
match k with Local=>true | Global=>bool_decide
(key<>strlit "heap_ptr" /\ key<>strlit "frame_mem_ptr" /\ key<>strlit "scratch_ptr") end.

Lemma write_safe_destination {F} k key v (s:state 64 F) :
safe_destination k key=true -> guest_arenas s -> guest_arenas (set_kvar k key v s).
Proof.
destruct k;[intros _ A;exact A|].
intros H (hp & fp & sp & (Hp & Fp & Sp) & O);apply bool_decide_spec in H.
exists hp,fp,sp;split;[|exact O];unfold arena_pointers;
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat split;repeat destruct (decide _);intuition congruence.
Qed.

Definition inert_primitive (p:prog 64) := match p with Assign k key _|ShMemLoad _ k key _=>safe_destination k key
|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue|panLang.ExtCall _ _ _ _ _=>true|_=>false end.
Fixpoint arena_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>arena_check allow a && arena_check allow b
| Dec _ _ _ b|While _ b=>arena_check allow b
| DecCall _ _ f _ b=>allow f && arena_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f && safe_destination k key
| _=>inert_primitive p end.
Lemma inert_arenas {F} p : inert_primitive p=true -> @arena_effect F p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_load in E;
repeat first [solve [injection E as <- <-;exact A]|
solve [injection E as <- <-;exact (write_safe_destination _ _ _ s H A)]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma while_arenas {F} g b : @arena_effect F b -> @arena_effect F (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma arena_check_sound {F} allow : @arena_env F allow -> forall p,arena_check allow p=true -> @arena_effect F p.
Proof.
intros Env p;induction p;cbn [arena_check];try apply inert_arenas;try apply IHp;try (intros Check;apply while_arenas,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: try apply Bool.andb_true_iff in Check as [Check Safe].
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|exact (write_safe_destination _ _ _ (set_locals (locals st) u) Safe Post)].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_arena_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if arena_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_arena_env {F} allow f : @arena_env F allow -> @arena_env F (add_arena_routine allow f).
Proof.
intros Env;unfold add_arena_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (arena_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (arena_check_sound allow Env body Check st t _ M A Run I) end.
Qed.
Lemma fold_property {A B:Type} (step:A->B->A) (P:A->Prop) (keep:forall a b,P a -> P (step a b)) xs :
forall a,P a -> P (fold_left step xs a).
Proof. induction xs as [|x xs IH];intros a H;[exact H|exact (IH (step a x) (keep a x H))]. Qed.
Definition fold_arena_env {F} := fold_property add_arena_routine (@arena_env F) (@extend_arena_env F).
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Definition sha_block := function_body guestFn_sha256_block.
Lemma sha_block_entry : FLOOKUP guest_table (strlit "sha256_block") =
Some ([(strlit "stp",One);(strlit "blk",One)],(sha_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Definition first_address := Op Add [Var Local (strlit "blk");panLang.Const (n2w 0)] : exp 64.
Lemma missing_shift {F} (s:state 64 F) k a b : eval s a=None -> eval s (panLang.Shift k a b)=None.
Proof. intro E;cbn [eval];rewrite E;reflexivity. Qed.
Lemma sha_block_reads {F} (s t:state 64 F) w value :
memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w ->
evaluate(sha_block,s)=(Some(panSem.Return value),t) -> writable_base w.
Proof.
intros D W E;destruct (Classical_Prop.classic (writable_base w)) as [H|bad];[exact H|exfalso].
assert (Addr:eval s first_address=Some(ValWord w)).
{ cbn [first_address eval extra.OPT_MMAP];rewrite W;
change (Some(ValWord(w+(n2w 0+n2w 0))%w)=Some(ValWord w));rewrite !(proj1 WORD_ADD_0);reflexivity. }
pose proof (out_of_range_load true s first_address w D Addr bad) as No.
change (eval s (LoadByte first_address)=None) in No.
assert (ShiftFail:eval s (panLang.Shift ast.Lsl (LoadByte first_address) (panLang.Const (n2w 24)))=None)
by (apply missing_shift,No).
unfold sha_block,function_body in E;cbn [guestFn_sha256_block body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s (Op ?op ?args)] =>
assert (Failed:eval s (Op op args)=None) by
(eapply failed_operand;[left;reflexivity|exact ShiftFail]);rewrite Failed in E;discriminate E end.
Qed.

Lemma sha_call_reads {F} (s t:state 64 F) stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "sha256_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E;destruct (eval s stp);try discriminate E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite (proj1 M),sha_block_entry in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(sha_block,?entry)] =>
destruct (evaluate(sha_block,entry)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate E;
exact (sha_block_reads entry u w _ (proj2 M) eq_refl B) end.
Qed.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz8a Qza Qz26 Qz1a.

Definition indexed_byte_address name := Op Add [local_arg name;local_arg "i"].
Definition byte_rank {F} name (s:state 64 F) := match eval s (indexed_byte_address name) with
| Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Definition reads_indexed_byte {F} name p := forall (s t:state 64 F) r, evaluate(p,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) -> exists v,eval s (LoadByte (indexed_byte_address name))=Some v.


Lemma key_step_progress {F} name p stride (s t:state 64 F) r :
@reads_indexed_byte F name p -> counter_effect (strlit "i") p=Some stride ->
counter_effect (strlit name) p=Some 0 -> 0<stride<=4 ->
mapped s -> evaluate(p,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> r=None /\ byte_rank name t<byte_rank name s.
Proof.
intros Start Inc Keep Small M Run Active.
destruct (Start s t r Run Active) as [v V].
unfold indexed_byte_address,local_arg in V;cbn [eval extra.OPT_MMAP] in V.
destruct (FLOOKUP (locals s) (strlit name)) as [[[base]|xs|nm xs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|ys|nm' ys]|] eqn:I;try discriminate V.
pose proof (indexed_pointer s name base idx B I) as A.
assert (Valid:writable_base(base+idx)%w).
{ destruct (Classical_Prop.classic (writable_base(base+idx)%w)) as [ok|bad];[exact ok|].
pose proof (out_of_range_load true s (indexed_byte_address name) _ (proj2 M) A bad) as Fail.
cbn [load_kind indexed_byte_address local_arg eval extra.OPT_MMAP] in Fail;rewrite B,I in Fail;congruence. }
pose proof (counter_effect_sound _ _ _ Keep s base B) as K.
pose proof (counter_effect_sound _ _ _ Inc s idx I) as J.
rewrite Run in K,J;destruct Active as [->| ->];[split;[reflexivity|]|contradiction].
rewrite (proj1 WORD_ADD_0) in K.
unfold byte_rank,indexed_byte_address;rewrite A,(indexed_pointer _ _ _ _ K J),WORD_ADD_ASSOC;cbn [ValWord].
unfold writable_base in Valid;change heapEnd with 33806089704 in *.
assert (Stride:w2n(n2w stride:word 64)=stride) by (rewrite w2n_n2w,N.mod_small;[reflexivity|change (stride<18446744073709551616);lia]).
unfold word_add at 1;rewrite w2n_n2w,Stride,N.mod_small;[lia|change (w2n(base+idx)%w+stride<18446744073709551616);lia].
Qed.

Lemma key_byte_loop {F} name g p stride : @reads_indexed_byte F name p ->
counter_effect (strlit "i") p=Some stride -> counter_effect (strlit name) p=Some 0 ->
0<stride<=4 -> source_cost p=Some 0 ->
@terminating_budget F (While g p) (1+heapEnd).
Proof.
intros Head Inc Keep Small Cost s r t M E Ok.
set (inv:=fun (st:state 64 F) n=>mapped st /\ n=1+byte_rank name st).
assert (Bound:clock s<=1*(1+byte_rank name s)+clock t).
{ eapply (ranked_while g p inv 1);[|split;auto|exact E|exact Ok].
intros st n v ret u [T ->] guard nz pos Run Good;split.
- pose proof (source_cost_sound p 0 Cost (dec_clock st)) as Price;rewrite Run in Price;cbn [snd dec_clock clock set_clock] in Price;lia.
- destruct ret as [exit|];[destruct exit|];try lia.
+ destruct (key_step_progress name _ _ (dec_clock st) u _ Head Inc Keep Small T Run (or_intror eq_refl)) as [FalseEq _];discriminate FalseEq.
+ exists (1+byte_rank name u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
pose proof (key_step_progress name _ _ (dec_clock st) u _ Head Inc Keep Small T Run (or_introl eq_refl)) as [_ Less];
change (byte_rank name (dec_clock st)) with (byte_rank name st) in Less;lia. }
assert (byte_rank name s<=heapEnd) by (unfold byte_rank;destruct (eval s (indexed_byte_address name)) as [[[w]| | ]|];lia);lia.
Qed.

Definition key_ticks := (1+heapEnd)+((1+heapEnd)+0).
End Qzef.

Module Qzf0.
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

Import Qz8a Qza Qz26 Qz1a.

Import Qzef.
Definition compact_body := function_body guestFn_nibble_list_to_compact.
Definition compact_step := match compact_body with
| Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq (While _ p) _))))=>p | _=>panLang.Skip end.
Lemma compact_reads {F} : @reads_indexed_byte F "nibs" compact_step.
Proof.
intros s t r E Active;destruct (eval s (LoadByte (indexed_byte_address "nibs"))) as [v|] eqn:V;[eauto|].
unfold compact_step,compact_body,function_body in E;cbn [guestFn_nibble_list_to_compact body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
rewrite (evaluate_eqn (StoreByte _ _)) in E;cbn [evaluate_body] in E.
pose proof (missing_shift s ast.Lsl _ (Const(n2w 4)) V) as ShiftFail.
match type of E with context [eval s (Op Or ?args)] =>
assert (No:eval s (Op Or args)=None) by (eapply failed_operand;[left;reflexivity|exact ShiftFail]);rewrite No in E end.
match type of E with context [eval s ?dst]=>destruct (eval s dst) as [[[w]| | ]|] end;
destruct Active as [->| ->];discriminate E.
Qed.
Definition compact_ticks := 0+((1+heapEnd)+0).
Theorem compact_price {F} : @terminating_callee F (strlit "nibble_list_to_compact") compact_ticks.
Proof.
apply (term_checked_callee _ [(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)] compact_body One);
[vm_compute;reflexivity|].
unfold compact_body,function_body;cbn [guestFn_nibble_list_to_compact body].
apply term_decl,term_decl,term_seq;[apply terminating_of_mapped,mapped_from_guest,free_body;reflexivity|].
apply term_decl,term_seq;[apply (key_byte_loop "nibs" _ _ 2);[exact compact_reads|..];vm_compute;repeat split;discriminate || reflexivity|].
apply terminating_of_mapped,mapped_from_guest,free_body;reflexivity.
Qed.
End Qzf0.

Module Qzf1.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Open Scope N_scope.
Import panLang.
Import Qz16 Qz71 Qz25 Qz73.
Fixpoint quote_with_loops m (cost:exp 64->prog 64->N) (p:prog 64) :=
match p with
| While g b=>Some(cost g b)
| Dec _ _ _ b=>quote_with_loops m cost b
| Seq a b=>both_cost N.add (quote_with_loops m cost a) (quote_with_loops m cost b)
| If _ a b=>both_cost N.max (quote_with_loops m cost a) (quote_with_loops m cost b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
both_cost (fun c n=>1+c+n) (FLOOKUP m f) (quote_with_loops m cost b)
| _=>summarize m p end.
Fixpoint loop_certificates {F} (cost:exp 64->prog 64->N) (p:prog 64) : Prop :=
match p with
| While g b=>@terminating_budget F p (cost g b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>@loop_certificates F cost b
| Seq a b|If _ a b=>@loop_certificates F cost a /\ @loop_certificates F cost b
| _=>True end.
Local Opaque summarize.
Lemma quote_with_loops_sound {F} m (Env:@term_sound F m) cost p n :
@loop_certificates F cost p -> quote_with_loops m cost p=Some n -> @terminating_budget F p n.
Proof.
revert p n;fix IH 1;intros p n H Q;destruct p;try exact (term_summarize m Env _ _ Q).
all:cbn [quote_with_loops loop_certificates] in H,Q.
- apply term_decl,IH;assumption.
- destruct (quote_with_loops m cost p1) eqn:A,(quote_with_loops m cost p2) eqn:B;try discriminate Q.
injection Q as <-;apply term_seq;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- destruct (quote_with_loops m cost p1) eqn:A,(quote_with_loops m cost p2) eqn:B;try discriminate Q.
injection Q as <-;apply term_test;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- injection Q as <-;exact H.
- destruct o as [[dst [[tag [slot tail]]|]]|];try exact (term_summarize m Env _ _ Q).
destruct (FLOOKUP m m0) eqn:A,(quote_with_loops m cost tail) eqn:B;try discriminate Q.
injection Q as <-;apply term_caught;[exact (Env _ _ A)|].
apply IH;assumption.
- match type of Q with context [FLOOKUP m ?f]=>destruct (FLOOKUP m f) eqn:A end;destruct (quote_with_loops m cost p) eqn:B;try discriminate Q.
injection Q as <-;apply term_bind;[exact (Env _ _ A)|apply IH;assumption].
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz8a Qza Qz26 Qz1a.

Import Qz8c Qzc Qz76.
Definition child_limit := Cmp Less (local_arg "i") (Const (n2w 16)) : exp 64.
Definition needs_child := Cmp Equal (local_arg "found") (Const (n2w 0)) : exp 64.
Definition truth_word (x:exp 64) := Cmp NotEqual (Const(n2w 0)) x.
Definition child_guard := Op And [truth_word child_limit;truth_word needs_child].

Lemma active_child_limit {F} (s:state 64 F) v :
eval s child_guard=Some(ValWord v) -> v<>n2w 0 ->
exists idx,has_word s (strlit "i") idx /\ signed_index idx<signed_limit (Const(n2w 16)).
Proof.
intros E NZ;unfold child_guard,truth_word in E.
remember (eval s child_limit) as l eqn:L;remember (eval s needs_child) as f eqn:Found.
cbn [eval extra.OPT_MMAP] in E.
fold (eval s child_limit) (eval s needs_child) in E.
rewrite <-L,<-Found in E.
destruct l as [[[w]| | ]|],f as [[[fval]| | ]|];try discriminate E.
apply (signed_guard_taken s (strlit "i") (Const(n2w 16)) w);[exact (eq_sym L)|].
intro Z;subst w;cbn [word_cmp ValWord] in E;change (bool_decide ((n2w 0:word 64)=n2w 0)) with true in E;destruct (bool_decide ((n2w 0:word 64)=fval)) in E;injection E as <-;apply NZ;reflexivity.
Qed.

Definition rlp_walk := match first_loop (function_body guestFn__node_rlp_fill) with
| Some(_,b)=>b | None=>panLang.Skip end.
Definition child_step := match first_loop rlp_walk with Some(_,b)=>b | None=>panLang.Skip end.


Definition child_prices := add_nested FEMPTY (strlit "_node_needs_rlp").
Lemma child_step_budget {F} : @terminating_budget F child_step 1.
Proof.
apply (nested_quote_sound child_prices);[apply add_nested_sound;intros f n L;discriminate L|vm_compute;reflexivity].
Qed.
Definition child_scan_ticks := 2*signed_limit (Const(n2w 16)).
Theorem child_scan_budget {F} : @terminating_budget F (While child_guard child_step) child_scan_ticks.
Proof.
apply (unit_loop_cost signed_index (strlit "i") child_guard child_step (signed_limit (Const(n2w 16))) 1).
- intros w L;apply (signed_index_step w 1 (signed_limit (Const(n2w 16))) L);vm_compute;discriminate || reflexivity.
- apply active_child_limit.
- reflexivity.
- exact child_step_budget.
Qed.
End Qzf2.

Module Qzf3.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz84 Qz73 Qz8d Qzed.
Open Scope N_scope.
Import Qz25.
Import Qzef.
Import Ast.
Import panLang.
Import Qzf0 Qz1f Qzd.
Definition walk_helpers := map strlit ["trap_with";"alloc";"node_new_leaf";"mpt_fail";
"node_invalidate";"memeq";"min";"common_prefix_length";
"memzero";"node_new_branch";"_create_branch_from_two_leaves";"node_new_ext";
"_insert_into_leaf";"_split_extension";"scratch_alloc";"memcpy";
"nibbles_concat";"_collapse_branch";"_delete_ext_finish";"scratch_mark";
"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";"rlp_bytes_encoded_len";
"rlp_value_encoded_len";"_node_rlp_begin";"_node_needs_rlp";"node_ref_len";
"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";
"rlp_encode_bytes";"keccak_f1600";"keccak_absorb_block";"keccak256";
"node_hash_cached";"node_write_ref";"_node_rlp_finish";"scratch_release"].
Definition walk_prices := fold_left add_nested walk_helpers (header_costs |+ (strlit "nibble_list_to_compact",compact_ticks)).
Lemma walk_prices_sound {F} : @term_sound F walk_prices.
Proof. apply (fold_property add_nested (@term_sound F) (@add_nested_sound F)),put_term;
[apply header_costs_sound|apply compact_price]. Qed.
Definition outer_step decl := match first_loop (function_body decl) with Some(_,b)=>b|None=>panLang.Skip end.
Import Qzf1 Qzf2.
Fixpoint outer_loops (p:prog 64) : list (exp 64 * prog 64) :=
match p with While g b=>[(g,b)]
| Seq a b|If _ a b=>outer_loops a++outer_loops b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>outer_loops b
| _=>[] end.
Definition erase_unwind := snd (nth 1 (outer_loops (function_body guestFn__mpt_delete_node_body)) (Const (words.n2w 0),panLang.Skip)).
Definition child_cost (_:exp 64) (_:prog 64) := child_scan_ticks.

Definition insert_step_ticks := 18446744113562779011.
Definition erase_step_ticks := 18446744073709551622.
Definition unwind_step_ticks := 9223372116561230552.
Definition fill_step_ticks := 827980480837859644946425631978.
Lemma traversal_step_quotes :
nested_quote walk_prices (outer_step guestFn__mpt_insert_node)=Some insert_step_ticks /\
nested_quote walk_prices (outer_step guestFn__mpt_delete_node_body)=Some erase_step_ticks /\
nested_quote walk_prices erase_unwind=Some unwind_step_ticks /\
quote_with_loops walk_prices child_cost rlp_walk=Some fill_step_ticks.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque walk_prices.
Theorem traversal_step_budgets {F} :
@terminating_budget F (outer_step guestFn__mpt_insert_node) insert_step_ticks /\
@terminating_budget F (outer_step guestFn__mpt_delete_node_body) erase_step_ticks /\
@terminating_budget F erase_unwind unwind_step_ticks /\
@terminating_budget F rlp_walk fill_step_ticks.
Proof.
destruct traversal_step_quotes as (I & D & U & R);split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ I)|].
split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ D)|].
split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ U)|].
apply (quote_with_loops_sound walk_prices walk_prices_sound child_cost rlp_walk _);[|exact R].
cbn [rlp_walk first_loop function_body guestFn__node_rlp_fill body loop_certificates child_cost];
repeat split;exact child_scan_budget.
Qed.
End Qzf3.

Module Qzf4.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz84 Qz73 Qz8d Qzed.
Open Scope N_scope.
Import Qz25.
Import Qzef.
Definition nibble_prices := add_nested (header_costs |+ (strlit "key_to_nibbles",key_ticks)) (strlit "mpt_nibble_key").



Definition traversal_prices del ins fill := fold_left add_nested
(map strlit ["scratch_mark";"scratch_release";"_mpt_delete_node";"mpt_set";
"mpt_fail";"node_rlp";"node_hash";"mpt_root"])
(nibble_prices |+ (strlit "_mpt_delete_node_body",del) |+ (strlit "_mpt_insert_node",ins)
|+ (strlit "_node_rlp_fill",fill)).













Local Opaque traversal_prices.
End Qzf4.

Module Qzf5.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz84 Qz73 Qz8d Qzed.
Open Scope N_scope.
Import Qz25.
Import Qzef.
Import Ast.
Import panLang.
Import Qzf0 Qz1f Qzd.
Import panSem panProps.
Import words.
Import Qzf1 Qzf2 Qzf3 Qzf4 Qz77 Qz1e.









(** The witness can include logical stack state. It only needs to exist
    on entry and after continuing iterations. *)





Definition traversal_quote p n := quote_with_loops walk_prices (fun _ _=>n) (function_body p).

Import Qz71.
Definition run_guard key := Cmp asm.NotEqual (Var Local (strlit key)) (Const(n2w 0)):exp 64.
Definition descent_guard := run_guard "go".
Definition stack_guard := run_guard "top".








Local Opaque walk_prices.
End Qzf5.

Module Qzf6.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz70 Qz6f.
Open Scope N_scope.

(** The rank only has to decrease along an executed back edge. The final
    guard is charged even when the body is never entered. *)
Theorem ranked_fine_work {F} charge g body (inv:state 64 F -> N -> Prop) price
(step:forall s n v r u, inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate (body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
(forall k, source_work charge body (dec_clock s)=Some k -> k<=price) /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t, inv s n -> evaluate (While g body,s)=(r,t) -> r<>Some TimeOut ->
forall k, source_work charge (While g body) s=Some k ->
k<=charge (While g body) + (charge (While g body)+price)*n.
Proof.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite source_work_unfold in W; cbn [work_layer] in W; unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb andb] in E,W;[injection W as <-;lia|].
destruct (clock s=?0) eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn [negb andb] in W. destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (step _ _ _ _ _ I G ltac:(intro e;apply (proj2 (bool_decide_spec _)) in e;congruence) ltac:(lia) B nt)
as [bound next].
destruct (source_work_total charge body (dec_clock s)) as [j J]. specialize (bound _ J).
rewrite <- source_work_unfold,J in W.
destruct res as [res|];[destruct res|]; cbn [repeats_loop] in W;
try solve [injection W as <-;nia].
all: destruct next as (m & smaller & next);
destruct (source_work_total charge (While g body) u) as [h H];
pose proof (IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as <-;nia.
Qed.

Import Qzf5 Qz1e.
Definition fine_budget {F} charge p budget :=
forall (s:state 64 F) r t k, mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work charge p s=Some k -> k<=budget.
End Qzf6.

Module Qzf7.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzeb Qz16 Qza.
Section Loops.
Variable charge : prog 64 -> N.

(** The first component pays for entering a statement. The second pays
    for a taken loop iteration, including any nested loop costs. *)
Fixpoint loop_prices (p:prog 64) : option (N*N) :=
let pair a b combine := match loop_prices a,loop_prices b with
| Some(x,i),Some(y,j)=>Some(charge p+combine x y,N.max i j)
| _,_=>None end in
match p with
| Dec _ _ _ q=>option_map (fun '(x,i)=>(charge p+x,i)) (loop_prices q)
| Seq a b=>pair a b N.add
| If _ a b=>pair a b N.max
| While _ b=>option_map (fun '(x,i)=>(charge p,N.max (charge p+x) i)) (loop_prices b)
| Call _ _ _|DecCall _ _ _ _ _=>None
| _=>Some(charge p,0) end.

Context {F:Type}.
Definition loop_price_sound (f:@subrun F) p :=
forall base rate s k,loop_prices p=Some(base,rate) -> f p s=Some k ->
k<=base+rate*(clock s-clock (snd (evaluate(p,s)))).

Lemma loop_price_layer lower :
(forall p,loop_price_sound lower p) -> forall p,loop_price_sound (work_layer charge lower) p.
Proof.
intros rec p;induction p;intros base rate st k Q W;cbn [loop_prices] in Q;cbn [work_layer] in W;
try discriminate Q;try solve [injection Q as <- <-;injection W as <-;lia].
- destruct (loop_prices p) as [[b i]|] eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (eval st e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;cbn [snd];nia].
destruct (work_layer charge lower p _) as [n|] eqn:N;[|discriminate W].
pose proof (IHp _ _ _ _ B N) as H. destruct (evaluate (p,_));injection W as <-.
cbn [snd clock set_locals] in *;lia.
- destruct (loop_prices p1) as [[b i]|] eqn:A,(loop_prices p2) as [[c j]|] eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (work_layer charge lower p1 st) as [x|] eqn:X;try pose proof (IHp1 _ _ st x A X) as L;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E;try discriminate W;rewrite ?E in L;cbn [snd] in L.
+ injection W as <-;cbn [snd];nia.
+ destruct (work_layer charge lower p2 t) as [y|] eqn:Y;[|discriminate W].
pose proof (IHp2 _ _ t y B Y) as R. destruct (evaluate(p2,t)) as [res u] eqn:D.
pose proof (evaluate_clock _ _ _ _ E);pose proof (evaluate_clock _ _ _ _ D).
injection W as <-;cbn [snd] in *;nia.
- destruct (loop_prices p1) as [[b i]|] eqn:A,(loop_prices p2) as [[c j]|] eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn [evaluate_body].
destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;cbn [snd];nia].
destruct (negb _);match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer charge lower q t) as [n|] eqn:X;[|discriminate W];
match goal with IH:loop_price_sound _ q, P:loop_prices q=Some(_,_) |- _ =>
pose proof (IH _ _ _ _ P X) end end;
injection W as <-;nia.
- destruct (loop_prices p) as [[b i]|] eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;cbn [snd];nia].
destruct (negb (bool_decide _));[|injection W as <-;cbn [snd];nia].
destruct (clock st=?0) eqn:Z;[injection W as <-;cbn [snd];nia|apply N.eqb_neq in Z];cbn [andb negb] in W.
destruct (work_layer charge lower p (dec_clock st)) as [n|] eqn:X;
destruct (evaluate(p,dec_clock st)) as [r t] eqn:E;try discriminate W.
pose proof (IHp _ _ _ _ B X) as L;rewrite E in L.
pose proof (evaluate_clock _ _ _ _ E) as T;cbn [clock dec_clock set_clock snd] in L,T.
destruct r as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve [injection W as <-;cbn [snd];nia].
all:destruct (lower (While e p) t) as [y|] eqn:Y;[|discriminate W].
all:assert (P:loop_prices (While e p)=Some(charge (While e p),N.max (charge (While e p)+b) i))
by (cbn [loop_prices];now rewrite B);
pose proof (rec _ _ _ _ _ P Y) as R;
destruct (evaluate(While e p,t)) as [out u] eqn:D;
pose proof (evaluate_clock _ _ _ _ D);
injection W as <-;cbn [snd] in *;nia.
Qed.

Theorem reflected_loop_work p : loop_price_sound (source_work charge) p.
Proof.
intros b i st k Q W.
assert (all_depth:forall d p,loop_price_sound (work_at charge d) p).
{ induction d;apply loop_price_layer;[intros q x j t n _ H;discriminate H|exact IHd]. }
exact (all_depth _ _ _ _ _ _ Q W).
Qed.
End Loops.

Definition loop_extra_price charge g b :=
let p:=While g b in match loop_prices charge p, summarize FEMPTY p with
| Some(_,rate),Some ticks=>Some(rate*ticks)
| _,_=>None end.
Import Qzf.
Lemma checked_loop_price {F} charge g b extra (s:state 64 F) k :
loop_extra_price charge g b=Some extra -> code s=guest_table ->
source_work charge (While g b) s=Some k -> k<=charge (While g b)+extra.
Proof.
intros Q C W. unfold loop_extra_price in Q.
destruct (loop_prices charge (While g b)) as [[base rate]|] eqn:P,
(summarize FEMPTY (While g b)) as [ticks|] eqn:T in Q;try discriminate Q.
injection Q as <-. pose proof (reflected_loop_work charge _ _ _ s k P W) as bound.
pose proof (summarize_sound FEMPTY ltac:(intros f n bad;discriminate bad) _ _ T s C) as clock_bound.
cbn [loop_prices] in P;destruct (loop_prices charge b) as [[x y]|];[injection P as <- _|discriminate P].
nia.
Qed.
End Qzf7.

Module Qzf8.
Import Base Classical.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz70 Qzb Qzc Qz76 Qz16 Qz10 Qz8c.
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
End Qzf8.

Module Qzf9.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzeb Qzec Qzf Qza.
Import mlstring.
Import string.
Import Ast.
Import Qzd Qz16.

Import Qzf7 Qzf8.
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
End Qzf9.

Module Qzfa.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzf9 Qz16 Qzf Qzeb Qzec Qzd Qzb.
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
End Qzfa.

Module Qzfb.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzeb Qz16 Qza.
Import Qzf7.
Import Qzd.
Import Ast.
Example memory_loop_prices :
loop_prices statement_steps (function_body guestFn_memcpy)=Some(38,96) /\
loop_prices statement_steps (function_body guestFn_memzero)=Some(36,65).
Proof. vm_compute;split;reflexivity. Qed.

Import Qzb Qz1c.
Import string.
Import mlstring.
Import finite_map.
Import Qzf Qzf9.
Import SourceSemantics.
Definition memory_fine_price name :=
if bool_decide (name=strlit "memcpy") then Some(38+96*39853227350) else
if bool_decide (name=strlit "memzero") then Some(36+65*39853227350) else None.
Lemma memory_fine_sound {F} :
@bounded_call statement_steps F (fun D=>D=ordinaryDomain) memory_fine_price.
Proof.
intros name args p ret price L Q.
unfold memory_fine_price in Q;destruct (bool_decide _) eqn:C in Q.
- apply bool_decide_spec in C;subst name;rewrite (proj2 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj1 checked_memory_routines) s D);lia.
- destruct (bool_decide _) eqn:Z in Q;[|discriminate Q]. apply bool_decide_spec in Z;subst name.
rewrite (proj1 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj2 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj2 checked_memory_routines) s D);lia.
Qed.

Lemma memcpy_fine_by_length {F} (s:state 64 F) size k :
size+32<dimword 64 -> has_word s (strlit "n") (n2w size) ->
source_work statement_steps (function_body guestFn_memcpy) s=Some k ->
k<=38+96*(size/8+size mod 8).
Proof.
intros cap arg W. pose proof (guest_scan_cost _ s _ (proj1 actual_scans) cap arg) as C.
rewrite scan_cost_exact in C.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W);lia.
Qed.
End Qzfb.

Module Qzfc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

(** A terminating path pays only for callees actually entered. A divergent
    callee can time out on every fuel and need not have a uniform price. *)
Section LoopPolicy.
Variable loop : exp 64 -> prog 64 -> option N.
Fixpoint normal_quote_using (callee:mlstring->option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>normal_quote_using callee b
| Seq a b=>sum_grades (normal_quote_using callee a) (normal_quote_using callee b)
| If _ a b=>both_cost N.max (normal_quote_using callee a) (normal_quote_using callee b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (normal_quote_using callee b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).

Fixpoint loop_obligations {F} (p:prog 64) : Prop := match p with
| Seq a b|If _ a b=>@loop_obligations F a /\ @loop_obligations F b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>@loop_obligations F b
| While g b=>forall extra,loop g b=Some extra -> @fine_budget F statement_steps p (statement_steps p+extra)
| _=>True end.
End LoopPolicy.

Definition normal_env {F} (callee:mlstring->option N) := forall name args p sh n,
FLOOKUP guest_table name=Some(args,(p,sh)) -> callee name=Some n -> @fine_budget F statement_steps p n.
Local Opaque guest_table evaluate source_work loop_extra_price.
Lemma normal_quote_using_sound {F} loop callee : @normal_env F callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [normal_quote_using] in Q;cbn [loop_obligations] in checked;cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (normal_quote_using loop callee p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ checked A entry _ _ j M B good J) end. injection W as <-;lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ left A s _ _ _ M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ left A s _ _ _ M L ltac:(discriminate) J).
pose proof (IH _ _ right B u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ left A s _ _ _ M E good J)|pose proof (IH _ _ right B s _ _ _ M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (normal_quote_using loop callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag));[destruct (FLOOKUP (eshapes s) m0) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (IH _ _ checked B entry _ _ _ mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(normal_quote_using loop callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
pose proof (IH _ _ checked B entry _ _ _ mid T good H) end. injection W as <-;lia.
Qed.

Definition normal_quote := normal_quote_using (loop_extra_price statement_steps).
Lemma default_loops {F} p : @loop_obligations (loop_extra_price statement_steps) F p.
Proof.
revert p;fix IH 1;intros p;destruct p;cbn [loop_obligations];try exact Logic.I;
try solve [split;apply IH|apply IH].
- intros n P s r t k M E good W;exact (checked_loop_price _ _ _ _ s k P (proj1 M) W).
- destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Lemma normal_quote_sound {F} callee : @normal_env F callee -> forall p n,
normal_quote callee p=Some n -> @fine_budget F statement_steps p n.
Proof. intros S p n;apply normal_quote_using_sound;[exact S|apply default_loops]. Qed.
End Qzfc.

Module Qzfd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qzfa Qzfb Qzf9 Qz6f Qzeb Qz16 Qzf Qz1e Qzb.
Open Scope N_scope.
Definition cached_price (m:summary_map) f :=
match FLOOKUP m f with Some n=>Some n|None=>memory_fine_price f end.
Definition remember_price (m:summary_map) f :=
match cached_price m f with Some _=>m|None=>
match FLOOKUP guest_table f with Some(_, (p,_))=>
match quote_layer statement_steps (cached_price m) p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Definition price_pass (m:summary_map) (ds:list(decl 64)) := List.fold_left (fun acc d=>match d with
| Function f=>remember_price acc (name f)|_=>acc end) ds m.
Fixpoint guest_prices (passes:nat) : summary_map :=
match passes with O=>FEMPTY|S n=>price_pass (guest_prices n) guestAst end.

Section Sound.
Context {F:Type}.
Definition cache_sound m := @bounded_call statement_steps F (fun D=>D=ordinaryDomain) (cached_price m).
Local Opaque guest_table.
Lemma remember_price_sound m name : cache_sound m -> cache_sound (remember_price m name).
Proof.
intros S. unfold remember_price. destruct (cached_price m name);[exact S|].
destruct (FLOOKUP guest_table name) as [[args [p ret]]|] eqn:L;[|exact S].
destruct (quote_layer statement_steps (cached_price m) p) as [n|] eqn:Q;[|exact S].
intros f params q sh price found entry. unfold cached_price in entry;rewrite FLOOKUP_UPDATE in entry.
destruct (decide _) as [same|diff].
- subst f;rewrite L in found;injection found as _ <- _;injection entry as <-.
exact (quote_layer_sound _ _ _ S _ _ Q).
- exact (S _ _ _ _ _ found entry).
Qed.
Lemma price_pass_sound m ds : cache_sound m -> cache_sound (price_pass m ds).
Proof. revert m;induction ds as [|d ds IH];intros m S;[exact S|].
apply IH;destruct d;try exact S;apply remember_price_sound,S. Qed.
Lemma guest_prices_sound n : cache_sound (guest_prices n).
Proof. induction n;[apply (@memory_fine_sound F)|apply price_pass_sound,IHn]. Qed.





End Sound.


Definition known_prices (qs:list(option N)) := List.fold_right (fun x n=>match x with Some _=>S n | None=>n end) O qs.
End Qzfd.

Module Qzfe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzb Qz9a.
Open Scope N_scope.
Import Qza1 Qza2 Qzd.
Import Ast.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> globals t=globals s.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> globals t=globals s.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;[|discriminate Check] end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals.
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
End Qzfe.

Module Qzff.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzb Qz9a.
Open Scope N_scope.
Definition scratch_credit (gs:fmap mlstring (panSem.v 64)) :=
match FLOOKUP gs (strlit "scratch_ptr"),FLOOKUP gs (strlit "frame_mem_ptr") with
| Some(Val(Word p)),Some(Val(Word low))=>
if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8
| _,_=>2+dimword 64/8 end.

Lemma scratch_credit_range gs : 0<scratch_credit gs<dimword 64.
Proof.
assert (Closed:0<2+dimword 64/8<dimword 64) by (vm_compute;split;discriminate || reflexivity).
unfold scratch_credit;destruct (FLOOKUP gs (strlit "scratch_ptr")) as [[[p]| | ]|],(FLOOKUP gs (strlit "frame_mem_ptr")) as [[[low]| | ]|];try exact Closed.
destruct (N.leb_spec (w2n low) (w2n p));[|exact Closed].
pose proof (w2n_lt p);assert ((w2n p-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia).
change (dimword 64/8) with 2305843009213693952 in *;change (dimword 64) with 18446744073709551616 in *;lia.
Qed.

Lemma scratch_call_spends {F} bytes pc ls sh (s t:state 64 F) value :
code s=guest_table -> 8<=w2n bytes ->
lookup_code guest_table (strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
scratch_credit (globals t)<scratch_credit (globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite scratch_lookup_sized in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (scratch_sized_return bytes _ _ _) in E;[|exact C|unfold has_word;
change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (p & low & P & Low & Above & Room & _ & _ & G).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in P;
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
unfold scratch_credit;cbn [globals set_locals] in G;rewrite G,!FLOOKUP_UPDATE;
rewrite P,Low;change ((if w2n low<=?w2n(scratch_base bytes p) then 1+(w2n(scratch_base bytes p)-w2n low)/8 else 2+dimword 64/8) <
(if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8));destruct (N.leb_spec (w2n low) (w2n (scratch_base bytes p)));[|lia].
destruct (N.leb_spec (w2n low) (w2n p)) as [Ord|Bad].
- specialize (Room Ord).
assert (Div:((w2n (scratch_base bytes p)-w2n low)+1*8)/8<=(w2n p-w2n low)/8) by (apply N.Div0.div_le_mono;lia).
rewrite (N.div_add (w2n (scratch_base bytes p)-w2n low) 1 8) in Div by lia;lia.
- pose proof (w2n_lt (scratch_base bytes p));assert ((w2n (scratch_base bytes p)-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia);lia.
Qed.
End Qzff.
