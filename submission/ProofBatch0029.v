From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0028 ProofBatch0011 ProofBatch0003 ProofBatch0008 ProofBatch0014 ProofBatch0023 ProofBatch0009 ProofBatch0012 ProofBatch0013 ProofBatch0022 ProofBatch0015 ProofBatch0019 ProofBatch0026 ProofBatch0017 ProofBatch0024 ProofBatch0016 ProofBatch0020.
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

Module Qc9I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import QaZ QaI QaC QhD Qag5 QbQ Qa8.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa6A QaDA.
Import Qayv QZR Qbf0.

Import QaOK.
Import Qaj Qfn QbF5 QaoE Qbpf QbF6.
Import Qc9H QaOM.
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
End Qc9I.

Module QbVy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import QaZ QaI QaC QhD Qag5 QbQ Qa8.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa6A QaDA.
Import Qayv QZR Qbf0.

Import QaOK.
Import Qaj Qfn QbF5 QaoE Qbpf QbF6.
Import Qb8Z.
Import QciQ QbrX.
Import Qc9I QbK4.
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
End QbVy.

Module Qbj4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaCQ QaXb QaM Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy QaDA.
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
End Qbj4.

Module Qc9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import Qag5 QaxB Qae QZR.
Import QS4 QqH QfP Qnk QawO QaM Qfn QaZ Qgr.
Import asm.
Import lemmas.
Import QgX Qae QZR.
Import Parameters.
Import QgQ Qnk.
Import QaBj Qdk QaA1 QgW Qa8 Qayv QhD.
Import QaCh QakI QaKZ QbaK.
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
End Qc9J.

Module QcuA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import Qc9J QaFg.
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

Import QaJP Qa8X Qe2 Q3s QaFh QaB QayJ QbQ.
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
End QcuA.

Module QcuB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import QaZ QaI QaC QhD Qag5 QbQ Qa8.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae Qa6A QaDA.
Import Qayv QZR Qbf0.

Import QaOK.
Import Qaj Qfn QbF5 QaoE Qbpf QbF6.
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
End QcuB.

Module QbGj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaCQ QaXb QaM Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy QaDA.
Import QcuA Qbj4 QcuB.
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
End QbGj.

Module Qc9K.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaCQ QaXb QaM Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy QaDA.
Import QcuA Qbj4 QcuB.
Import QbGj.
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
End Qc9K.

Module Qb1S.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaCQ QaXb QaM Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy QaDA.
Import QcuA Qbj4 QcuB.
Import QbGj.
Import Qc9K.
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
End Qb1S.

Module Qbpm.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaCQ QaXb QaM Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy QaDA.
Import Qbj4.
Import Qb1S QbGj.
Import Qcu Qajj QiV.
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
End Qbpm.

Module Qc9L.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaXb Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy.
Import Qbj4.
Import Qb1S QbGj.
Import Qcu Qajj QiV.
Import QaM QaCQ QaDA Qbpm.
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
End Qc9L.

Module QbPH.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb Qayv.
Import QaFg QayJ Qe2 Q3s QaB QaZ QbQ QaXb Qa8.
Import QbyL QbGf QaJP QbrX.
Import QbyM QaFh Qa8X.
Import QbGg QbGh QbK2.
Import QbK3 QaOM Qbj2 Qbj3 QbK4 QbVy.
Import Qbj4.
Import Qb1S QbGj.
Import Qcu Qajj QiV.
Import QaM QaCQ QaDA Qbpm.
Import Qc9L.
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
End QbPH.

Module QaDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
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
End QaDD.

Module QasK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
Import lemmas.
Import QjP Qjc QgS QaB QaM QhD QJ QdQ QbQ.
Definition unwind_finish := match erase_unwind with Dec _ _ _ (Seq p _) => p | _ => panLang.Skip end.
Definition unwind_pop : prog 64 := Assign Local top_key (panLang.Load One (increment top_key (n2w 0))).
Definition unwind_node := panLang.Load One (increment top_key (n2w 8)).
Lemma unwind_code : erase_unwind=Dec (strlit "fnode") One unwind_node (Seq unwind_finish unwind_pop).
Proof. reflexivity. Qed.
End QasK.

Module Qxk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QbQ Qbcu QaOK QaCQ QayJ Q3s Qlj Qajj QaZ QfP.
Import QaFh QaJP QZR QaDA Qayv Qbvd Qay Qe2.
Import Qcu.
Import Qh0 Qbpm.
Import QbPH Qbj4.
Import lemmas.
Import QjP Qjc QgS QaB QaM QhD QJ QdQ QbQ.
Import QasK Qhi Qa8 QvM.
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
assignments_only tail=true -> QaM.framed top_key tail=true ->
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
End Qxk.

Module Qek.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qxk QasK Qe2 QU QgW Qa8 QZ QaB QN QaU Qat.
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

Import Qhi QhD QbQ.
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
End Qek.

Module Qi3.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qae Qcu QaDD Qhl QcS QQ Qek.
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
exists u;split;[exact L|split;[exact(Qhl.globals_check_sound _ copy_globals_env (copy_call dst src len) eq_refl s u _ C Copy)|]].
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
End Qi3.

Module QaK2.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qae Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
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
End QaK2.

Module QaNW.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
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
End QaNW.

Module QxQ.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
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
End QxQ.

Module QaNa.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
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
End QaNa.

Module Qdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qci QJD Qcy Qaj QJ Qaa QU Qfn QaC QaI QY QT QN Qcu QaL Qt1 QaA Qdf.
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
Import Qa5.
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
End Qdb.

Module QyE.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QaNa Qdb.
Import panProps.



Lemma tail_never_normal {F} f es (s t:state 64 F): evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_)) as [[r|] u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End QyE.

Module Qky.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QJ Qjc QU QdQ QaM QaI QbQ QaZ QyE.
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
End Qky.

Module Qat1.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QJ Qjc QU QdQ QaM QaI QbQ QaZ QyE.
Import Qky Qag Qce QY Qg8.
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
End Qat1.

Module QasL.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qae Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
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
End QasL.

Module QyJ.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QJ Qjc QU QdQ QaM QaI QbQ QaZ QyE.
Import Qky Qag Qce QY Qg8.
Import Qat1 QasL Qeu.
Definition result_call f args:prog 64 := panLang.Call (Some(Some(Local,strlit "res"),None)) (strlit f) args.
Definition branch_finish := Seq delete_child_store (result_call "_collapse_branch" [named "fnode"]).
Definition ext_args := [named "fnode";panLang.Load One(increment top_key(n2w 24));saved_slot;named "res"].
Definition ext_finish :=result_call "_delete_ext_finish" ext_args.
Definition frame_kind_guard := Cmp Equal (panLang.Load One(increment top_key(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches : unwind_finish=If frame_kind_guard ext_finish branch_finish.
Proof. reflexivity. Qed.
End QyJ.

Module Qk4.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QJ QU QdQ QaM QaI QbQ QaZ QyE.
Import Qky Qag Qce QY Qg8.
Import Qat1 QasL Qeu.
Import QyJ Qaf.
Import QgS Qjc Qg6 QcE Qlj Qla Qjk Qav6 QQ QaF Qg3 QjP.
Definition frame_credit limit {F} (s:state 64 F):=
1+(limit-N.max scratchStart (local_index s "top"))/40.
End Qk4.

Module Q0f.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import Qci QdQ.
Definition auth_branch:=match declaration_named (strlit "auth_regular_gas") intrinsic_body with
|Some(Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Definition tx_field off:=panLang.Load One (Op asm.Add [Var Local(strlit "tx");Const(n2w off)]):exp 64.





Definition floor_suffix:=match declaration_named(strlit "floor_tokens_in_calldata") intrinsic_body with Some p=>p|None=>Skip end.
Definition auth_path:=Seq auth_branch floor_suffix.




Import QaA.



Import alist.
Import Qeo Qce Qmc QbW Qag Qbs Qfn.
Definition tx_key:=strlit "tx".
Definition sender_key:=strlit "sender".
Lemma transaction_parameter {F} (s:state 64 F) f actuals p ls sh decl shape:
OPT_MMAP(eval s) tx_args=Some actuals ->
FLOOKUP guest_table f=Some([(tx_key,One);(sender_key,One)],(decl,shape)) ->
code s=guest_table ->lookup_code(code s)f actuals=Some(p,(ls,sh)) ->
FLOOKUP ls tx_key=FLOOKUP(locals s)tx_key.
Proof.
intros A D C L;cbn [tx_args loc OPT_MMAP eval option.OPTION_BIND] in A.
unfold tx_key,sender_key in *.
destruct(FLOOKUP(locals s)(strlit "tx")) as [v|];[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "sender")) as [w|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as _ <- _|discriminate L].
cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition fee_mark (p:prog 64):=match p with Seq (If _ (Assign Local nm _) _) _=>bool_decide(nm=strlit "auth_regular_gas")|_=>false end.




Lemma same_tx_fields {F} (a b:state 64 F):
FLOOKUP(locals a)tx_key=FLOOKUP(locals b)tx_key ->memory_globals a=memory_globals b ->
memaddrs a=memaddrs b ->forall off,eval a(tx_field off)=eval b(tx_field off).
Proof.
intros Ptr M Dom off;unfold tx_field;cbn [eval OPT_MMAP option.OPTION_BIND];unfold tx_key in Ptr;rewrite Ptr.
destruct(FLOOKUP(locals b)(strlit "tx")) as [[[x]| |]|];try reflexivity.
cbn [ValWord mem_load mem_load_f is_wf_shape];pose proof(f_equal fst M) as Mem;change(memory a=memory b) in Mem.
rewrite Dom,Mem;reflexivity.
Qed.
End Q0f.

Module Q4W.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Qkv Qgr QZ QQ QfP Qcu.
Import Parameters SourceSemantics.
Definition token_body:=function_body guestFn_count_tokens_in_data.
Definition token_address:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte token_address)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
Definition token_step:=Seq(If zero_test(inc "zeros")Skip)(inc "i").
Definition token_guard:exp 64:=Cmp asm.Lower(loc "i")(loc "n").
Definition token_loop:=While token_guard token_step.
Lemma inc_result {F} k (s t:state 64 F) w:has_word s(strlit k)w ->evaluate(inc k,s)=(None,t) ->
t=set_var(strlit k)(ValWord(w+n2w 1)%w)s.
Proof. intros H E;destruct(assignment_state _ _ _ _ E) as (v & V & ->);rewrite(increment_eval _ _ _ _ H) in V;injection V as <-;reflexivity. Qed.
Lemma token_step_values {F} (s t:state 64 F) p i n z:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "i")i ->has_word s(strlit "n")n ->has_word s(strlit "zeros")z ->
w2n z<=w2n i ->w2n i<w2n n ->evaluate(token_step,s)=(None,t) ->
exists zz,has_word t(strlit "i")(i+n2w 1)%w /\has_word t(strlit "zeros")zz /\
w2n zz<=w2n i+1 /\sourceBase<=w2n(p+i)%w<heapEnd.
Proof.
intros M P I Nn Z Zi Lt E;destruct(seq_done _ _ _ _ E) as (m & Test & Add).
assert(Addr:eval s token_address=Some(ValWord(p+i)%w)).
{ cbn [token_address loc eval OPT_MMAP];rewrite P,I;change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Read:exists v,eval s(LoadByte token_address)=Some v).
{ pose proof Test as T;rewrite evaluate_eqn in T;cbn [evaluate_body zero_test eval] in T;
rewrite Addr in T;cbn [ValWord] in T;cbn [eval];rewrite Addr;cbn [ValWord];destruct(mem_load_byte _ _ _ _);[eauto|discriminate T]. }
destruct Read as (v & V);destruct(loaded_inside true _ _ _ (proj2 M) V) as (a & A & Range);rewrite Addr in A;injection A as <-.
assert(Im:has_word m(strlit "i")i) by (unfold has_word;rewrite(QaM.framed_sound (strlit "i") (If zero_test(inc "zeros")Skip) eq_refl _ _ _ Test Logic.I);exact I).
pose proof(inc_result _ _ _ _ Im Add) as ->.
destruct(if_or_skip _ _ _ _ Test) as [(a & _ & _ & B)| ->].
- pose proof(inc_result _ _ _ _ Z B) as ->;exists(z+n2w 1)%w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[rewrite frame_slot_offset;pose proof(w2n_lt n);lia|exact Range]]].
- exists z;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia.
Qed.
Lemma token_loop_count {F} (s t:state 64 F) p i n z:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "i")i ->has_word s(strlit "n")n ->has_word s(strlit "zeros")z ->
w2n z<=w2n i ->w2n i<=w2n n ->evaluate(token_loop,s)=(None,t) ->
exists zz,has_word t(strlit "zeros")zz /\has_word t(strlit "n")n /\w2n zz<=w2n n /\w2n n<=w2n i+arena_rank (p+i)%w 1.
Proof.
remember(clock s) as fuel;revert s t i z Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i z -> M P I Nn Z Zi In E;unfold token_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body token_guard loc eval] in E;rewrite I,Nn in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection E as <-;exists z;repeat split;assumption || lia. }
destruct(clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(token_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(falls_through_sound token_step eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
destruct(token_step_values (dec_clock s) u p i n z M P I Nn Z Zi Lt Step) as (zz & Next & Zz & Fit & Range).
assert(Pu:has_word u(strlit "p")p) by (unfold has_word;rewrite(QaM.framed_sound (strlit "p") token_step eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:has_word u(strlit "n")n) by (unfold has_word;rewrite(QaM.framed_sound (strlit "n") token_step eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;apply N.eqb_neq in Clock;cbn [clock set_clock dec_clock] in Cl.
destruct(IH (clock u) ltac:(lia) u t (i+n2w 1)%w zz eq_refl (mapped_preserved _ _ _ _ Step M) Pu Next Nu Zz ltac:(lia) ltac:(lia) E)
as (last & Lz & Ln & Small & Budget).
pose proof(arena_rank_decreases (p+i)%w 1 ltac:(split;reflexivity || discriminate) Range) as Dec.
rewrite WORD_ADD_ASSOC in Budget;exists last;repeat split;assumption || lia.
Qed.
Definition token_result:exp 64:=Op asm.Add[loc "zeros";Panop Mul[Op asm.Sub[loc "n";loc "zeros"];Const(n2w 4)]].
Theorem counted_calldata {F} (s t:state 64 F) p n ret:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(token_body,s)=(Some(panSem.Return ret),t) ->
exists tokens,ret=ValWord tokens /\w2n n<=window_budget 1 /\w2n n<=w2n tokens<=4*w2n n.
Proof.
intros M P Nn Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (z & u & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A) as (i & v & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st) in * end.
change(evaluate(Seq token_loop (panLang.Return token_result),start)=(Some(panSem.Return ret),v)) in B.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(token_loop,start)) as [[r|] last] eqn:Loop.
{ injection B as -> _;exfalso;assert(No:@return_spec F (fun _=>False) token_loop) by (apply while_return_spec;intros a b rv H;exact(falls_through_sound token_step eq_refl _ _ _ H));exact(No _ _ _ Loop). }
assert(Ps:has_word start(strlit "p")p) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:has_word start(strlit "n")n) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn).
assert(Is:has_word start(strlit "i")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Zs:has_word start(strlit "zeros")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(token_loop_count start last p (n2w 0) n (n2w 0) M Ps Is Ns Zs ltac:(lia) ltac:(apply N.le_0_l) Loop) as (zz & Z & Nn' & Le & Bound).
assert(Cap:w2n n<=window_budget 1).
{ change(w2n n<=0+arena_rank(p+n2w 0)%w 1) in Bound;unfold arena_rank in Bound;unfold window_budget;rewrite !N.div_1_r in *;lia. }
apply returned_expression in B;cbn [token_result loc eval OPT_MMAP option.OPTION_BIND] in B;rewrite Z,Nn',Z in B.
change(Some(ValWord(zz+((n-zz)*n2w 4+n2w 0))%w)=Some ret) in B;rewrite(proj1 WORD_ADD_0) in B;injection B as <-.
eexists;split;[reflexivity|split;[exact Cap|]].
assert(Small:4*w2n n<dimword 64) by (change(w2n n<=31104957929) in Cap;change(4*w2n n<2^64);lia).

unfold word_add,word_mul;rewrite !w2n_n2w;rewrite word_sub_w2n by (apply WORD_LS;lia).
change (4 mod dimword 64) with 4;rewrite (N.mod_small ((w2n n-w2n zz)*4)) by lia;rewrite N.mod_small by lia;lia.
Qed.
Import alist.
Import Qci Qag Qce Q0f.
Definition data_site:=match declaration_named (strlit "data_cost") intrinsic_body with Some p=>p|None=>Skip end.
Definition data_tail:=match data_site with Dec _ _ _ b=>b|_=>Skip end.


Theorem priced_data_tail {F} (s t:state 64 F) ret:
mapped s -> evaluate(intrinsic_body,s)=(Some(panSem.Return ret),t) ->
exists u last d n,reached intrinsic_body s data_tail u /\evaluate(data_tail,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(locals u)tx_key=FLOOKUP(locals s)tx_key /\memory_globals u=memory_globals s /\has_word u(strlit "data_n")n /\w2n n<=window_budget 1 /\has_word u(strlit "data_cost") d /\ w2n d<=16*w2n n.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E) as (ptr & a & P & A & _).
destruct(scalar_load_word _ _ _ P) as (p & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (len & b & Nn & B & _).
destruct(scalar_load_word _ _ _ Nn) as (n & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Site:reached intrinsic_body s (DecCall(strlit "tokens_in_calldata") One(strlit "count_tokens_in_data")
[loc "data";loc "data_n"] data_site) start).
{ unfold start;eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact P|reflexivity]]|eapply dec_run;[exact Nn|reflexivity]]. }
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site B) as (vs & pc & ls & rt & val & mid & end_ & Args & Look & Enter & Call & Cont & Tail).
assert(D:FLOOKUP guest_table(strlit "count_tokens_in_data")=Some([(strlit "p",One);(strlit "n",One)],(token_body,One))) by (vm_compute;reflexivity).
cbn [loc eval OPT_MMAP option.OPTION_BIND] in Args;unfold start in Args;cbn [set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE in Args;injection Args as <-.
assert(C:code start=guest_table) by apply M.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Pc:has_word child(strlit "p")p) by (unfold has_word,child;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:has_word child(strlit "n")n) by (unfold has_word,child;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(counted_calldata child mid _ _ _ M Pc Nc Call) as (tok & -> & Cap & Lo & Hi).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & z & V & Body & _).
cbn [eval OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V;injection V as <-.
assert(At:reached intrinsic_body s data_tail (set_var(strlit "data_cost")(ValWord(tok*n2w 4)%w)(set_var(strlit "tokens_in_calldata")(ValWord tok)(set_locals(locals start)mid)))).
{ eapply reached_child;[exact Cont|eapply dec_run;[cbn [eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]]. }
eexists _,z,(tok*n2w 4)%w,n;split;[exact At|split;[exact Body|]].
split;[unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(read_only_sound no_reads (@no_reads_sound F) token_body eq_refl child mid _ (proj1 M) Call)|].
split;[unfold has_word,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Cap|split]].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold word_mul;rewrite w2n_n2w;change (w2n(n2w 4:word 64)) with 4;rewrite N.mod_small;[lia|change(w2n n<=31104957929) in Cap;change(w2n tok*4<2^64);lia].
Qed.
End Q4W.

Module Q4X.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient intrinsic_body with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Definition recipient_test:=match recipient_choice with If g _ _=>g|_=>Const(n2w 0) end.
Definition transfer_choice:=match recipient_choice with If _ _ q=>q|_=>Skip end.
Definition recipient_tail:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.






Definition init_expr:exp 64:=Panop Mul[Const(n2w 2);Shift ast.Lsr (increment(strlit "data_n")(n2w 31))(Const(n2w 5))].
Lemma init_expr_bound {F} (s:state 64 F) v:eval s init_expr=Some v ->
exists w,v=ValWord w /\w2n w<2^60.
Proof.
unfold init_expr;cbn [eval OPT_MMAP option.OPTION_BIND];fold(eval s(increment(strlit "data_n")(n2w 31))).
destruct(eval s(increment(strlit "data_n")(n2w 31))) as [[[x]| |]|];try discriminate.
intro V;change(Some(ValWord((n2w 2)*word_lsr x 5)%w)=Some v) in V;injection V as <-;eexists;split;[reflexivity|].
unfold word_mul;rewrite w2n_n2w,w2n_lsr;change((2*(w2n x/32)) mod (2^64)<2^60).
pose proof(w2n_lt x);change(w2n x<2^64) in H;rewrite N.mod_small;lia.
Qed.
Definition recipient_bounds {F} (s:state 64 F):=exists r i,has_word s recipient r /\has_word s init_code i /\w2n r<=12000 /\w2n i<2^60.
Lemma recipient_priced {F} (s t:state 64 F):
has_word s recipient(n2w 0) ->has_word s init_code(n2w 0) ->
evaluate(recipient_choice,s)=(None,t) ->recipient_bounds t.
Proof.
intros R I E.
change(evaluate(If recipient_test (Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code init_expr)) transfer_choice,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _) in E.
- destruct(seq_done _ _ _ _ E) as (u & A & B);destruct(assignment_state _ _ _ _ A) as (v & [= <-] & ->).
destruct(assignment_state _ _ _ _ B) as (val & V & ->);destruct(init_expr_bound _ _ V) as (n & -> & Bound).
exists(n2w 12000),n;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;exact Bound.
- destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & _ & _ & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Rs:has_word start recipient(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Is:has_word start init_code(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(Il:has_word last init_code(n2w 0)) by (unfold has_word;lazymatch type of Body with evaluate(?p,_)=_=>rewrite(QaM.framed_sound init_code p eq_refl _ _ _ Body Logic.I) end;exact Is).
assert(Rl:exists n,has_word last recipient n /\ w2n n<=12000).
{ destruct(if_or_skip _ _ _ _ Body) as [(a & _ & _ & Run)| ->];[|exists(n2w 0);split;[exact Rs|vm_compute;discriminate]].
destruct(seq_done _ _ _ _ Run) as (tmp & A & More);destruct(assignment_state _ _ _ _ A) as (v' & [= <-] & ->).
destruct(if_or_skip _ _ _ _ More) as [(b & _ & _ & Add)| ->].
- destruct(assignment_state _ _ _ _ Add) as (v' & Sum & ->);cbn [eval OPT_MMAP set_var set_locals locals option.OPTION_BIND] in Sum;rewrite FLOOKUP_UPDATE in Sum;injection Sum as <-.
eexists;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
- exists(n2w 3000);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate]. }
destruct Rl as (n & Nn & Small);exists n,(n2w 0);split;[apply leave_word;[discriminate|exact Nn]|split;[apply leave_word;[discriminate|exact Il]|split;[exact Small|reflexivity]]].
Qed.
End Q4X.

Module Qd2.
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
Import QN QT QaF QaN QgH QmY Qag QaL QJ Qa5 Qcy Qao QaR.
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
End Qd2.
