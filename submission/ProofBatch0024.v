From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0009 ProofBatch0014 ProofBatch0010 ProofBatch0006 ProofBatch0005 ProofBatch0023 ProofBatch0012 ProofBatch0008 ProofBatch0013 ProofBatch0019 ProofBatch0007 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0021 ProofBatch0004 ProofBatch0022.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.

Module Qz300.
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
Import Qz2fa Qz7d.
Definition inverse_body:=function_body guestFn_fq12_inv.
Definition inverse_marks (post:N)(p:prog 64):option N:=match p with
| While (panLang.Const _) _=>Some outer_cost | While _ _=>Some post|_=>None end.
Definition post_loop:=match marked_regions (inverse_marks 0) inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.


Abbreviation final_loop_quote := (counted_quote (normal_lookup scalar_table) 2 post_loop).
Definition post_cost:=37876.


Abbreviation inverse_quote := (region_quote (inverse_marks post_cost) (fun _ _=>None) (normal_lookup scalar_table) inverse_body).
Definition inverse_cost:=177627395532729877925206767894319362694054.


Local Opaque post_loop euclid_outer outer_cost region_quote normal_lookup scalar_table inverse_body.
End Qz300.

Module Qz301.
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
Definition rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\lead<bn_prime /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
division_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.




Definition continuing_free (p:prog 64):Prop:=forall F (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma bind_cont_free key sh f args p:continuing_free p ->continuing_free(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[r|] z];[destruct r|];try discriminate E.
destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma decl_cont_free key sh e p:continuing_free p ->continuing_free(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma seq_cont_free a b:continuing_free a ->continuing_free b ->continuing_free(Seq a b).
Proof. intros A B F;exact(@seq_no_continue F a b (A F)(B F)). Qed.
Lemma pass_cont_free:continuing_free euclid_pass.
Proof.
repeat first [apply bind_cont_free|apply decl_cont_free|apply seq_cont_free|
solve[intros F;apply while_catches_continue]|solve[intros F;apply no_continue_checked;reflexivity]|
solve[intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[w]|vs|nm vs]|];try discriminate E;destruct(negb _) in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.

Import Qz1a3 Qz2ff Qz300.
End Qz301.

Module Qz302.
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
Import Qz1 Qz2a Qz18 Qz3 Qz5 Qz3e Qz27b Qz78 Qz3c Qz1b Qz195.
Open Scope N_scope.
Definition loop_parts(i:nat)(p:prog 64):=List.nth i (outer_loops p) (Const(n2w 0),panLang.Skip).
Definition width_parts:=loop_parts 0 (function_body guestFn_sort_elems).
Definition left_parts:=loop_parts 0 (snd width_parts).
Definition merge_parts:=loop_parts 0 (snd left_parts).
Definition copy_i_parts:=loop_parts 1 (snd left_parts).
Definition copy_j_parts:=loop_parts 2 (snd left_parts).
Definition cursor:=strlit "k".


Definition width_prefix:=match snd width_parts with Dec _ _ _ (Seq p _) =>p|_=>panLang.Skip end.
Definition double_width:=Assign Local (strlit "width") (Panop Mul [loc "width";Const(n2w 2)]).
Definition swap_tail:=Dec(strlit "swap") One (loc "src")
(Seq (Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap")) double_width)).
Lemma width_row_shape:snd width_parts=Dec(strlit "left") One (Const(n2w 0)) (Seq width_prefix swap_tail).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p (s t:state 64 F) w:
Qz3e.framed key p=true ->evaluate(p,s)=(None,t) ->has_word s key w ->has_word t key w.
Proof. intros Safe E W;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e (s t:state 64 F) w:
eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->has_word t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma sort_width_step {F} (s t:state 64 F) width:
has_word s (strlit "width") width ->evaluate(snd width_parts,s)=(None,t) ->
has_word t (strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite width_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & SeqRun & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ SeqRun) as (mid & Pre & Tail).
assert(Wm:has_word mid(strlit "width") width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(normal_decl _ _ _ _ _ _ Tail) as (tmp & end_ & Tmp & Swaps & ->);apply leave_word;[discriminate|].
destruct(seq_done _ _ _ _ Swaps) as (a & A & Next).
destruct(seq_done _ _ _ _ Next) as (b & B & Double).
assert(Wb:has_word b(strlit "width") width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn [loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition clamp_to_n key:=If (Cmp Lower (loc "n") (Var Local key))
(Assign Local key (loc "n")) panLang.Skip.
Definition add_clamped key x y tail:=Dec key One (Op Add[Var Local x;Var Local y])
(Seq(clamp_to_n key) tail).
Lemma choose_clamp {F} key (s t:state 64 F) limit value:key<>strlit "n" ->
has_word s (strlit "n") limit ->has_word s key value ->
evaluate(clamp_to_n key,s)=(None,t) ->
has_word t key (if w2n limit <? w2n value then limit else value) /\
(forall k,k<>key ->FLOOKUP(locals t) k=FLOOKUP(locals s) k).
Proof.
intros Diff N V E;unfold clamp_to_n in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite N,V in E;
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change (evaluate(Assign Local key (loc "n"),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE || idtac.
+ destruct(decide(key=key));congruence.
+ intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Lemma clamped_entry {F} key x y body (s t:state 64 F) a b n:
key<>strlit "n" ->has_word s x a ->has_word s y b ->has_word s (strlit "n") n ->
evaluate(add_clamped key x y body,s)=(None,t) ->exists mid out,
evaluate(body,mid)=(None,out) /\ t=leave_local s out key /\
has_word mid key (if w2n n<?w2n (a+b)%w then n else (a+b)%w) /\
(forall k,k<>key ->FLOOKUP(locals mid) k=FLOOKUP(locals s) k).
Proof.
intros Diff A B N E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & V & SQ & End).
cbn [eval extra.OPT_MMAP] in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v) in V;rewrite(proj1 WORD_ADD_0) in V;injection V as <-.
destruct(seq_done _ _ _ _ SQ) as (mid & C & Tail).
set(entry:=set_var key (ValWord(a+b)%w) s) in *.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry) k=FLOOKUP(locals s) k)
by(intros k K;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:has_word entry(strlit "n") n) by(unfold has_word;rewrite Kept by congruence;exact N).
assert(Ve:has_word entry key (a+b)%w) by(unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(choose_clamp key entry mid n _ Diff Ne Ve C) as (Vm & Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition left_tail:=match snd left_parts with
Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma left_row_shape:snd left_parts=add_clamped (strlit "mid")(strlit "left")(strlit "width")
(add_clamped (strlit "right")(strlit "mid")(strlit "width") left_tail).
Proof. reflexivity. Qed.

Definition sort_loop (parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition finish_left:=Assign Local(strlit "left")(loc "right").
Lemma left_tail_commit {F} (s t:state 64 F) right:
has_word s(strlit "right") right ->evaluate(left_tail,s)=(None,t) ->
has_word t(strlit "left") right.
Proof.
intros R Run;change left_tail with (Dec(strlit "i") One (loc "left")
(Dec(strlit "j") One (loc "mid") (Dec(strlit "k") One (loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts) finish_left)))))) in Run.
do 3 (lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_ =>
let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in
destruct(normal_decl _ _ _ _ _ _ Run) as (v & out & V & Next & ->);
apply leave_word;[discriminate|];
assert (Rn:has_word(set_var key v st)(strlit "right") right)
by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);
clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3 (let mid:=fresh "middle" in destruct(seq_done _ _ _ _ Run) as (mid & Pre & Tail);
assert(Rn:has_word mid(strlit "right") right) by
(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);
clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.

Definition clipped n a b : word 64:=if w2n n<?w2n (a+b)%w then n else (a+b)%w.
Lemma sort_left_step {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
evaluate(snd left_parts,s)=(None,t) ->
has_word t(strlit "left")(clipped n (clipped n left width) width).
Proof.
intros L W N Run;rewrite left_row_shape in Run.
destruct(clamped_entry (strlit "mid") _ _ _ _ _ _ _ _ ltac:(discriminate) L W N Run) as (a & b & Next & -> & Mid & Frame).
assert(Wa:has_word a(strlit "width") width) by(unfold has_word;rewrite Frame by discriminate;exact W).
assert(Na:has_word a(strlit "n") n) by(unfold has_word;rewrite Frame by discriminate;exact N).
destruct(clamped_entry (strlit "right") _ _ _ _ _ _ _ _ ltac:(discriminate) Mid Wa Na Next) as (c & d & End & -> & Right & _).
apply leave_word;[discriminate|];apply leave_word;[discriminate|];exact(left_tail_commit _ _ _ Right End).
Qed.

Lemma clipped_value n a b:w2n a+w2n b<18446744073709551616 ->
w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b) by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec (w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem sort_left_advances {F} (s t:state 64 F) left width n:
has_word s(strlit "left") left ->has_word s(strlit "width") width ->has_word s(strlit "n") n ->
w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->
evaluate(snd left_parts,s)=(None,t) ->exists next,has_word t(strlit "left") next /\
w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run; eexists;split;[exact(sort_left_step _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width)) by(apply clipped_value;lia).
rewrite clipped_value by lia;rewrite M;lia.
Qed.
End Qz302.

Module Qz303.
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
Import Qz2a4 Qz1bb Qz264 Qz277.
Import Qz78 Qz77 Qzba Qz7a Qz1d9 Qz7d Qzce Qzc Qzb.
Import words.
Import Qz2 Qz1 Qz301 Qz302 Qz7b Qz17 Qzf.
Import Parameters.
Definition trie_loop_on {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.


Definition trie_iter_bound:=2^64.


Definition local_index {F} (s:state 64 F) key:=ordered_index w2n s (strlit key).


Definition address_rank {F} key (s:state 64 F):=trie_iter_bound-local_index s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End Qz303.

Module Qz304.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz7b Qzce Qz7d Qz2a4 Qz277 Qz78 Qz7a Qz77 Qzba Qz1d9 Qzc Qzb.
Open Scope N_scope.
Definition trie_ops_helpers:=List.map strlit ["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition trie_ops_table:=fold_left add_counted_call trie_ops_helpers depth_table.








Definition outer_quote tab extra f:=normal_quote_using (fun _ _=>Some extra) (normal_lookup tab)(function_body f).






Import Qz303 Qz302 Qz2 Qz301 Qz7b Qz17 Qz77.
Definition ins_cost:=4621034552769848181339238339137038637334541.
Definition del_cost:=9242069085572688670675209568354012160327698.
Definition fill_cost:=207414727900823564752229649694701785248421386722984913.




Definition trie_wrappers:=List.map strlit ["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].


Import Qzbe Qz265 Qz72 Qz263 Qz32.
Local Opaque guest_table ins_cost del_cost fill_cost.
Lemma trie_base_env {F} root (start:state 64 F):reached_env root start (normal_lookup trie_ops_table).
Proof.
apply(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start)).
intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
Qed.
Definition insert_row:=outer_step guestFn__mpt_insert_node.
Lemma insert_fine_row {F}:@fine_budget F statement_steps insert_row (segment_price insert_row insert_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1 (@traversal_step_budgets F))]. Qed.
Lemma erase_fine_row {F}:@fine_budget F statement_steps erase_step (segment_price erase_step erase_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2 (@traversal_step_budgets F)))]. Qed.
Lemma unwind_fine_row {F}:@fine_budget F statement_steps erase_unwind (segment_price erase_unwind unwind_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj1(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
Lemma fill_fine_row {F}:@fine_budget F statement_steps rlp_walk (segment_price rlp_walk fill_step_ticks).
Proof. apply tick_work;[vm_compute;reflexivity|exact(proj2(proj2(proj2 (@traversal_step_budgets F))))]. Qed.
End Qz304.

Module Qz305.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2bf Qz2bb Qz2b5 Qz251 Qz1c5 Qz1c2 Qz1bf Qz50 Qz1 Qzdb Qz152 Qz64.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import Qz60 Qz11 Qz46 Qz4c Qz1c1 Qz250 Qzc Qz10 Qz125 Qz7f Qz90 Qz1c6 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18a Qz2c0 Qz3c Qz1c4 Qz6f.
Lemma call_keeps_go {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_dispatch_call,s)=(None,t) ->source_work statement_steps frame_dispatch_call s=Some k ->
FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(frame_fetch_byte s t E) as (b & B).
destruct(frame_call_execution _ _ _ _ C B E W) as (z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct (discard_returned_grade _ _ _ _ _ Handler H) as (vs & p & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma leave_other_local {F} (s t:state 64 F) key name:key<>name ->
FLOOKUP(locals(leave_local s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold leave_local;cbn [set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.

Lemma guard_or_cleanup {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/eval t frame_guard=eval s frame_guard.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
- right;assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last;apply leave_word;[discriminate|apply leave_word;[discriminate|exact D]]. }
destruct(finish_skipped last fin h Dl Finish H) as (-> & _).
unfold frame_guard;cbn [eval];rewrite leave_other_local by discriminate;unfold last;rewrite !leave_other_local by discriminate.
rewrite(call_keeps_go (frame_call_state(before_selection s)pc) u n C Call N);unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz305.

Module Qz306.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz191 Qz3e Qz3c Qz7e Qz105 Qz305.
Open Scope N_scope.
Definition unbound_key (keys:list mlstring) name:=negb(existsb (fun x=>bool_decide(x=name)) keys).
Fixpoint check_local_post (marks:prog 64->bool) keys (p:prog 64):bool:=
if marks p then true else match p with
|Seq a b|If _ a b=>check_local_post marks keys a && check_local_post marks keys b
|Dec k _ _ b|DecCall k _ _ _ b=>unbound_key keys k && check_local_post marks keys b
|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring)
(P:state 64 F->Prop) (keep:forall s t,same_slots keys s t->P s->P t)
(marks:prog 64->bool)
(marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma restore_post k (s t:state 64 F):unbound_key keys k=true -> P t -> P(leave_local s t k).
Proof.
intros K;apply keep;intros key In;apply leave_other_local;intro Eq;subst key.
unfold unbound_key in K;apply Bool.negb_true_iff in K.
assert(existsb (fun x=>bool_decide(x=k))keys=true) by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem check_local_post_sound p:check_local_post marks keys p=true ->
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn [check_local_post] in C;
match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;
try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with (x:=k) in C;[exact(framed_sound k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as [A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [v|] eqn:Val;[|discriminate].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v (proj1(Bool.negb_true_iff _) A))|exact Old].
- destruct(sequence_normal _ _ _ _ E) as (u & L & T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [[[w]| | ]|] eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run e p1 p2 st w Val)) as Here.
destruct(negb _) eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate];destruct(clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st))) as [[exit|] u] eqn:Call;[destruct exit|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u (ex_intro _ vs (conj Args(conj L Clock))) Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _) A)|exact Old].
Qed.
End LocalPost.
End Qz306.

Module Qz307.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Definition advance_by (delta:exp 64):prog 64:=
Seq (Assign Local(strlit "next_level")(Op Add [Var Local(strlit "level");delta]))
(Assign Local(strlit "go")(panLang.Const(n2w 1))).


Definition advance_arg (p:prog 64):option (exp 64):=match p with
|Seq (Assign Local k (Op Add [Var Local l;d])) (Assign Local g (panLang.Const w))=>
if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1) then Some d else None
|_=>None end.




Definition pending_level {F} (s:state 64 F):=inactive (strlit "go") s \/ local_index s "level"<local_index s "next_level".
Definition insert_keys:=map strlit ["go";"level";"next_level"].
Lemma keep_pending {F} (s t:state 64 F):same_slots insert_keys s t ->pending_level s ->pending_level t.
Proof.
intros Keep;unfold pending_level,inactive,local_index,ordered_index,has_word;
rewrite (Keep (strlit "go") ltac:(left;reflexivity)),(Keep (strlit "level") ltac:(right;left;reflexivity)),
(Keep (strlit "next_level") ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.


Definition insert_choice:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq p _)))))=>p
|_=>panLang.Skip end.
End Qz307.

Module Qz308.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Qz307 Qz1b Qz78 Qzf.


Local Opaque evaluate.


Definition insert_tail:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))))=>p
|_=>panLang.Skip end.
Definition final_level_copy:=Assign Local (strlit "level")(Var Local(strlit "next_level")):prog 64.
End Qz308.

Module Qz309.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Definition prefix_scan_guard:=Cmp Lower (Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition prefix_scan_body:=match function_body guestFn_common_prefix_length with DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ p) _))=>p|_=>panLang.Skip end.
Local Opaque evaluate guest_table.
Lemma prefix_row_return {F} (s t:state 64 F) i v:has_word s(strlit "i") i ->
evaluate(prefix_scan_body,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;
unfold prefix_scan_body in E;cbn [function_body guestFn_common_prefix_length body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;rewrite I0 in E;destruct(_<=?_) in E;[injection E as -> _;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma prefix_scan_return {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(While prefix_scan_guard prefix_scan_body,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<w2n n.
Proof.
remember(clock s) as k eqn:K;revert s K;induction k as [k IH] using(well_founded_induction N.lt_wf_0);intros s -> N0 E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s _) as [[[w]| | ]|] eqn:G;try discriminate;destruct(bool_decide(w=n2w 0)) eqn:Z;[discriminate|].
destruct(clock s=?0) eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0) by(intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz) as (i & bound & I0 & Upper & Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound)) in Upper;rewrite N0 in Upper;injection Upper as <-.
destruct(evaluate(prefix_scan_body,dec_clock s)) as [[exit|] u] eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as <- _;exists i;split;[exact(prefix_row_return (dec_clock s) u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R) as Clock;cbn [clock dec_clock set_clock] in Clock;
apply(IH (clock u) ltac:(lia) u eq_refl);[unfold has_word;rewrite(framed_sound (strlit "n") prefix_scan_body eq_refl (dec_clock s) u _ R I);exact N0|exact E].
Qed.

Lemma prefix_scan_result {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(Seq (While prefix_scan_guard prefix_scan_body) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While prefix_scan_guard prefix_scan_body,s)) as [[r|] u] eqn:R.
- injection E as -> _;destruct(prefix_scan_return _ _ _ _ N0 R) as (w & V & B);exists w;split;[exact V|lia].
- apply returned_expression in E;cbn [eval] in E;rewrite(framed_sound (strlit "n") (While prefix_scan_guard prefix_scan_body) eq_refl s u None R I),N0 in E.
exists n;injection E as <-;split;reflexivity.
Qed.
Lemma prefix_min_decl:FLOOKUP guest_table(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem common_prefix_length_bound {F} (s t:state 64 F) al bl out:
code s=guest_table ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\w2n w<=w2n al /\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & end_ & Args & Look & Call & Tail & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Al,Bl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Code,prefix_min_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
assert(A:has_word en(strlit "a")al /\has_word en(strlit "b")bl) by(unfold en,has_word;split;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(function_body guestFn_min,en)=(Some(panSem.Return val),z)) in Call.
rewrite(min_execution en al bl (proj1 A)(proj2 A)) in Call;injection Call as <- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & u & [= <-] & Scan & _).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in Scan end.
assert(N0:has_word entry(strlit "n")(select_word true al bl)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(prefix_scan_result entry u _ _ N0 Scan) as (w & Val & B);exists w;split;[exact Val|].
unfold select_word in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
Qed.
End Qz309.

Module Qz30a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Definition insertion_prefix_args:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");
Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP guest_table(strlit "common_prefix_length")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma insertion_matched_prefix {F} (s u:state 64 F) pc ls rt val seg sl key level klen:
code s=guest_table ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")klen ->
Qz7e.entry_call s (strlit "common_prefix_length") insertion_prefix_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists w,val=ValWord w /\w2n w<=w2n sl /\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len (vs & Args & L & Clock) Run.
unfold insertion_prefix_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some [ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
apply(common_prefix_length_bound en u sl (klen-level)%w val Code);[| |exact Run].
all:unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz30a.

Module Qz30b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Definition insert_child_arms := match insert_choice with
|If _ _ (Dec _ _ _ (Seq _ (Seq _ (If _ _ (If _ ext branch)))))=>(ext,branch)
|_=>(panLang.Skip,panLang.Skip) end.
Definition insert_extension:=fst insert_child_arms.
Definition insert_branch:=snd insert_child_arms.
Definition extension_matched:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ p _)))=>p|_=>panLang.Skip end.
Definition branch_descends:=match insert_branch with If _ _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.
End Qz30b.

Module Qz30c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qz9a Qzf.


Lemma unbind_pending {F} k (s t:state 64 F):unbound_key insert_keys k=true ->pending_level t ->pending_level(leave_local s t k).
Proof.
intros Good;apply keep_pending;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))insert_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Lemma compare_locals {F} (s:state 64 F) a b x y:
has_word s a x ->has_word s b y ->
eval s (Cmp Equal(Var Local a)(Var Local b))=Some(ValWord(if bool_decide(x=y) then n2w 1 else n2w 0)).
Proof. intros A B;cbn [eval];rewrite A,B;reflexivity. Qed.
Lemma node_field_value {F} (s:state 64 F) node off w val:
has_word s(strlit "node")node ->memory s(node+n2w off)%w=panSem.Word w ->
eval s (panLang.Load One(increment (strlit "node")(n2w off)))=Some val -> val=ValWord w.
Proof.
intros Node M E;cbn [eval] in E;rewrite(increment_eval _ _ _ _ Node) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct(classical_dec _);[rewrite M in E;now injection E|discriminate].
Qed.
Lemma normal_bind_clock {F} k sh fn args p (s t:state 64 F):
evaluate(DecCall k sh fn args p,s)=(None,t) -> clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
End Qz30c.

Module Qz30d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Qz307 Qz308 Qz30c.
Local Opaque evaluate.
Definition remaining_at {F} (s:state 64 F) cursor :=
let length:=n2w(local_index s "klen"):word 64 in
ordered_index (fun w=>w2n(length-w)%w) s (strlit cursor).
Definition pending_remaining {F} (s:state 64 F):=
inactive(strlit "go")s \/ remaining_at s "next_level"<remaining_at s "level".
Definition cursor_keys:=map strlit ["go";"level";"next_level";"klen"].
Lemma remaining_frame {F} (s t:state 64 F) key:
FLOOKUP(locals t)(strlit "klen")=FLOOKUP(locals s)(strlit "klen") ->
FLOOKUP(locals t)(strlit key)=FLOOKUP(locals s)(strlit key) ->remaining_at t key=remaining_at s key.
Proof. intros L K;unfold remaining_at,local_index,ordered_index;now rewrite L,K. Qed.


Lemma preserve_pending_remaining {F} (s t:state 64 F):same_slots cursor_keys s t ->pending_remaining s ->pending_remaining t.
Proof.
intros Keep [Off|Less];[left;unfold inactive,has_word in *;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma modular_advance (length level step:word 64):0<w2n step<=w2n(length-level)%w ->
w2n(length-(level+step))%w<w2n(length-level)%w.
Proof. intros (Pos & Bound);rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma remaining_advance {F} d (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->
eval s d=Some(ValWord step) ->0<w2n step<=w2n(length-level)%w ->
evaluate(advance_by d,s)=(None,t) ->pending_remaining t.
Proof.
intros L K D B E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite V in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;destruct(is_valid_value _ _ _ _) in Tail;[injection Tail as <-|discriminate].
right;unfold remaining_at,local_index,ordered_index;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step))%w<w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply modular_advance;exact B.
Qed.
End Qz30d.

Module Qz30e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qz9a Qzf.
Import Qz159 Qz30d Qz30c.
Lemma preserved_remaining {F} p (s t:state 64 F):
forallb(fun k=>framed k p) cursor_keys=true ->evaluate(p,s)=(None,t) ->pending_remaining s ->pending_remaining t.
Proof.
intros C E;apply preserve_pending_remaining;intros k H;apply forallb_forall with(x:=k) in C;[exact(framed_sound k p C s t None E I)|exact H].
Qed.
Lemma unbind_remaining {F} k (s t:state 64 F):unbound_key cursor_keys k=true ->pending_remaining t ->pending_remaining(leave_local s t k).
Proof.
intros Good;apply preserve_pending_remaining;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

Lemma child_remaining {F} a b c d (s t:state 64 F) level length step:
framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->0<w2n step<=w2n(length-level)%w ->
evaluate(Seq a(Seq b(Seq c(advance_by d))),s)=(None,t) ->pending_remaining t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B1 & Rest);destruct(sequence_normal _ _ _ _ Rest) as (z & C & Run).
assert(Keep:forall k,framed k (Seq a(Seq b c))=true -> FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn [framed] in H;apply Bool.andb_true_iff in H as [Fa H];apply Bool.andb_true_iff in H as [Fb Fc].
rewrite(framed_sound k c Fc v z None C I),(framed_sound k b Fb u v None B1 I);exact(framed_sound k a Fa s u None A I). }
apply(remaining_advance d z t level length step);[unfold has_word;rewrite(Keep _ Fr);exact Lv|unfold has_word;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma extension_match_remaining {F} (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->has_word s(strlit "pl")step ->
0<w2n step<=w2n(length-level)%w ->evaluate(extension_matched,s)=(None,t) ->pending_remaining t.
Proof.
intros L K P B E;eapply child_remaining in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn [eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Lemma words_differ_remaining (level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0) as [Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0) by(rewrite <-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite <-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
Theorem branch_remaining {F} (s t:state 64 F):evaluate(insert_branch,s)=(None,t) ->pending_remaining s ->pending_remaining t.
Proof.
intros E Old;let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t)) in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
destruct(FLOOKUP(locals s)(strlit "level")) as [[[level]| | ]|] eqn:L;try discriminate Test;
destruct(FLOOKUP(locals s)(strlit "klen")) as [[[len]| | ]|] eqn:K;try discriminate Test.
pose proof(compare_locals s _ _ level len L K) as Guard;destruct(bool_decide(level=len)) eqn:Eq.
- rewrite(take_true _ _ _ _ Guard) in E;eapply preserved_remaining;[|exact E|exact Old];reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (idx & done0 & Read & Body & ->).
apply unbind_remaining;[reflexivity|].
eapply child_remaining in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact K]|].
change(0<1<=w2n(len-level)%w);split;[reflexivity|apply words_differ_remaining;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same].
Qed.
End Qz30e.

Module Qz30f.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz7b Qzce Qz7d Qz2a4 Qz277 Qz78 Qz7a Qz77 Qzba Qz1d9 Qzc Qzb.
Open Scope N_scope.
Import Qz304 Qz303 Qz301 Qz32 Qz2 Qz17.
Local Opaque segment_price trie_ops_table ins_cost del_cost fill_cost guest_table evaluate.





Import Qz27b Qz105.
Lemma if_cont_free g a b:continuing_free a ->continuing_free b ->continuing_free(If g a b).
Proof.
intros A B F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| | ]|];try discriminate.
destruct(negb _);[exact(A _ _ _ E)|exact(B _ _ _ E)].
Qed.
Fixpoint row_free (p:prog 64):bool:=match p with
| While _ _=>true | Seq a b|If _ a b=>row_free a && row_free b
| Dec _ _ _ b|DecCall _ _ _ _ b=>row_free b | _=>no_continue_check p end.
Lemma row_free_sound p:row_free p=true ->continuing_free p.
Proof.
induction p;try solve[intro H;intro F;apply no_continue_checked;exact H].
- intro H;apply decl_cont_free;exact(IHp H).
- cbn [row_free];intros H;apply Bool.andb_true_iff in H as [A B];exact(seq_cont_free _ _ (IHp1 A)(IHp2 B)).
- cbn [row_free];intros H;apply Bool.andb_true_iff in H as [A B];exact(if_cont_free _ _ _ (IHp1 A)(IHp2 B)).
- intros _ F;apply Qz27b.while_no_continue.
- intro H;apply bind_cont_free;exact(IHp H).
Qed.
End Qz30f.

Module Qz310.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Qz307 Qz308 Qz30c.
Local Opaque evaluate.
Import Qz30d Qz30f Qz78 Qz7b Qzc Qzba.
Local Opaque evaluate.
Lemma copied_remaining {F} (s t:state 64 F):pending_remaining s ->
evaluate(final_level_copy,s)=(None,t) ->inactive(strlit "go")t \/remaining_at t "level"<remaining_at s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn [final_level_copy evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "next_level")) as [v|] eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
destruct P as [H|H];[left;unfold inactive,has_word in *|right;unfold remaining_at,local_index,ordered_index in *;rewrite V in H];
cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma tail_remaining {F} (s t:state 64 F):pending_remaining s ->evaluate(insert_tail,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<remaining_at s "level".
Proof.
intros P E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B & T');destruct(sequence_normal _ _ _ _ T') as (z & C & End).
assert(Keep:same_slots cursor_keys s z).
{ intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];repeat match goal with
|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(framed_sound key q ltac:(reflexivity) st u None Run I)
end;reflexivity. }
destruct(copied_remaining z t (preserve_pending_remaining _ _ Keep P) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame s z "level") in H;try exact H;apply Keep;cbn;tauto.
Qed.
End Qz310.

Module Qz311.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qz9a Qzf.
Import Qz159 Qz30d Qz30c.
Import Qz30e.
Definition positive_extension {F} (s:state 64 F):=forall node len,has_word s(strlit "node")node ->
memory s(node+n2w 40)%w=panSem.Word len ->0<w2n len.
Lemma successful_node_read {F} (s:state 64 F) off v:
eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some v ->
exists node w,has_word s(strlit "node")node /\memory s(node+n2w off)%w=panSem.Word w /\v=ValWord w.
Proof.
intros Read;assert(N:exists node,has_word s(strlit "node")node).
{ unfold has_word;cbn [eval increment extra.OPT_MMAP] in Read;destruct(FLOOKUP(locals s)(strlit "node")) as [[[node]| | ]|] eqn:H;[exists node;reflexivity| | |];destruct(is_wf_shape (structs s) One) in Read;discriminate Read. }
destruct N as (node & N);destruct(memory s(node+n2w off)%w) as [w] eqn:W;exists node,w;split;[exact N|split;[exact W|exact(node_field_value s node off w v N W Read)]].
Qed.
Lemma cursor_arguments {F} (b:state 64 F) vs seg sl:
has_word b(strlit "seg")seg ->has_word b(strlit "sl")sl ->extra.OPT_MMAP(eval b)insertion_prefix_args=Some vs ->
exists key level len,has_word b(strlit "key")key /\has_word b(strlit "level")level /\has_word b(strlit "klen")len.
Proof.
intros S L A;cbn [insertion_prefix_args extra.OPT_MMAP eval] in A;rewrite S,L in A;unfold has_word.
destruct(FLOOKUP(locals b)(strlit "key")) as [[[key]| | ]|];destruct(FLOOKUP(locals b)(strlit "level")) as [[[level]| | ]|];try discriminate A;
destruct(FLOOKUP(locals b)(strlit "klen")) as [[[len]| | ]|];try discriminate A;exists key,level,len;repeat split;reflexivity.
Qed.
Theorem extension_remaining {F} (s t:state 64 F):
code s=guest_table ->positive_extension s ->evaluate(insert_extension,s)=(None,t) ->
pending_remaining s ->pending_remaining t.
Proof.
intros Code Positive E Pending.
destruct(normal_decl _ _ _ _ _ _ E) as (x & u & Read & B & ->).
destruct(successful_node_read s 32 x Read) as (node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_decl _ _ _ _ _ _ B) as (y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as [sl] eqn:Len;rewrite(node_field_value a node 40 sl y Na Len Read2) in Call.
pose proof(Positive node sl Node Len) as Pos.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as (vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:has_word b(strlit "seg")seg) by(unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word b(strlit "sl")sl) by apply bind_same.
destruct(cursor_arguments b vs seg sl S L Args) as (key & level & klen & K & Lv & Kl).
assert(Site:Qz7e.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run) as (w & -> & _ & Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z)) in *.
assert(Has:has_word after(strlit "pl")w /\ has_word after(strlit "sl")sl /\ has_word after(strlit "level")level).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as (Pl & Sl & Current).
assert(Length:has_word after(strlit "klen")klen) by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply unbind_remaining;[reflexivity|apply unbind_remaining;[reflexivity|apply unbind_remaining;[reflexivity|]]].
pose proof(compare_locals after _ _ w sl Pl Sl) as Guard;destruct(bool_decide(w=sl)) eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(take_true _ _ _ _ Guard) in Tail.
exact(extension_match_remaining after done0 level klen sl Current Length Pl (conj Pos Bound) Tail).
- rewrite(take_false _ _ _ _ Guard) in Tail;eapply preserved_remaining;[|exact Tail|];[reflexivity|].
apply(preserve_pending_remaining s);[|exact Pending]. intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz311.

Module Qz312.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qz9a Qzf.
Import Qz159 Qz30d Qz30c.
Import Qz30e.
Import Qz17 Qz310 Qz311 Qz19d Qz78 Qz1d9 Qzc Qz10.
Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition remaining_post p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->pending_remaining s ->pending_remaining t.






Lemma dec_post k sh e p:unbound_key cursor_keys k=true ->remaining_post p ->remaining_post(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply( unbind_remaining k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(preserve_pending_remaining s);[exact(unshadowed cursor_keys k s s v (proj1(Bool.negb_true_iff _) Good))|exact Pre].
Qed.




Definition insertion_descent_price remaining:=4+(4+segment_price insert_row insert_step_ticks)*(1+remaining).


End Remaining.
End Qz312.

Module Qz313.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz7b Qzce Qz7d Qz2a4 Qz277 Qz78 Qz7a Qz77 Qzba Qz1d9 Qzc Qzb.
Open Scope N_scope.
Import Qz304 Qz303 Qz301 Qz32 Qz2 Qz17.
Import Qz30f Qz263 Qz72 Qz277 Qzbe.
Local Opaque guest_table trie_ops_table ins_cost del_cost fill_cost.
Lemma decl_mpt_insert_node:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decl_mpt_delete_node_body:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One)],(function_body guestFn__mpt_delete_node_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decl_node_rlp_fill:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma declmpt_set:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma declmpt_root:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz313.

Module Qz314.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Definition insertion_tail:=Seq (While descent_guard insert_row)(panLang.Return(Var Local(strlit "result"))).
Definition insert_decl k n p:=Dec(strlit k)One (Const(n2w n))p:prog 64.
Definition insertion_prologue:=insert_decl "result" 0 (insert_decl "slot" 0(insert_decl "go" 1 insertion_tail)).
Example insertion_prologue_checked:function_body guestFn__mpt_insert_node=insertion_prologue.
Proof. reflexivity. Qed.


Local Opaque insertion_descent_price.



Local Transparent insertion_descent_price.
End Qz314.

Module Qz315.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz304 Qz7a Qz303 Qz30d Qz312 Qz2 Qz1 Qzd2 Qz5d Qzbd Qz17 Qz7e Qzc.
Open Scope N_scope.
Import extra.
Import alist.
Import Qz313 Qz314 Qz3c.
Definition set_insert_args:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));
RField 1(Var Local(strlit "nk"));Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")].




Local Opaque guest_table function_body.
Theorem set_insert_arguments {F} (s:state 64 F) ptr n pc ls sh:
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) ->
entry_call s (strlit "_mpt_insert_node")set_insert_args pc ls sh ->code s=guest_table ->
pc=function_body guestFn__mpt_insert_node /\
has_word(set_locals ls(dec_clock s))(strlit "klen")n /\
has_word(set_locals ls(dec_clock s))(strlit "level")(n2w 0).
Proof.
intros Pair (vs & Args & Lookup & Clock) Code.
cbn [set_insert_args OPT_MMAP eval] in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")), (FLOOKUP(locals s)(strlit "vptr")), (FLOOKUP(locals s)(strlit "vlen"));try discriminate Args.
change(Some [v;ptr;ValWord n;ValWord(n2w 0);v0;v1]=Some vs) in Args.
injection Args as <-.
unfold lookup_code in Lookup.
rewrite Code,decl_mpt_insert_node in Lookup.
lazymatch type of Lookup with (if ?ok then _ else _)=_=>destruct ok eqn:Ok end.
2: discriminate Lookup.
injection Lookup as Pc Ls Sh.
subst pc ls sh.
split;[reflexivity|];unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qz315.

Module Qz316.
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
Fixpoint mark_preserved key (p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>mark_preserved key b
| Seq a b | If _ a b=>mark_preserved key a && mark_preserved key b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| StoreByte _ _|Store32 _ _|panLang.Continue|panLang.Break=>true
| _=>false end.

Lemma mark_preserved_sound {F} key p : mark_preserved key p=true -> @keeps_slot F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn [mark_preserved] in C;cbn [set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [mark_preserved] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- repeat match type of E with context [match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- repeat match type of E with context [match ?scrut with _=>_ end]=>destruct scrut end;injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- injection E as <- <-;reflexivity.
- injection E as <- <-;reflexivity.
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [mark_preserved] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
Definition erase_mark k (marks:list mlstring):=filter(fun x=>negb(bool_decide(x=k)))marks.
Definition surviving_marks p (marks:list mlstring):=filter(fun x=>mark_preserved x p)marks.
Definition capture_mark k f (args:list(exp 64)) marks:=
if bool_decide(f=strlit "heap_mark") then match args with []=>k::marks|_=>erase_mark k marks end else erase_mark k marks.
Definition check_release f (args:list(exp 64)) marks:=if bool_decide(f=strlit "heap_release") then
match args with [Var Local k]=>existsb(fun x=>bool_decide(x=k))marks|_=>false end else true.
Fixpoint check_marks marks (p:prog 64):bool:=match p with
|Seq a b=>check_marks marks a && check_marks(surviving_marks a marks)b
|If _ a b=>check_marks marks a && check_marks marks b
|While _ b=>check_marks(surviving_marks b marks)b
|Dec k _ _ b=>check_marks(erase_mark k marks)b
|DecCall k _ f args b=>check_release f args marks && check_marks(capture_mark k f args marks)b
|Call(Some(_,Some(_, (k,b)))) f args=>check_release f args marks && check_marks(erase_mark k marks)b
|Call _ f args=>check_release f args marks
|_=>true end.
Definition mark_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=check_marks [] (fst(snd(snd d))).
Example all_heap_releases_checked:forallb mark_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz316.

Module Qz317.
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
Import Qz316 Qz1ad Qz1d.
Section Marks.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition captured_before c (v:panSem.v 64):=exists st key sh tail,
reached root start (DecCall key sh (strlit "heap_mark") [] tail) st /\
c<clock st /\ FLOOKUP(globals st)(strlit "heap_ptr")=Some v.
Lemma capture_earlier c d v:d<=c ->captured_before c v ->captured_before d v.
Proof. intros H (st & key & sh & tail & Site & T & Ptr);exists st,key,sh,tail;repeat split;auto;lia. Qed.
Definition mark_values names (s:state 64 F):=forall k,List.In k names ->
exists v,FLOOKUP(locals s)k=Some v /\ captured_before (clock s) v.
Lemma no_marks s:mark_values [] s.
Proof. intros k []. Qed.
Lemma marked_local_result names (s t:state 64 F) p r:
mark_values names s ->evaluate(p,s)=(r,t) ->resumes r ->mark_values(surviving_marks p names)t.
Proof.
intros Marks Run Ok k Inside;apply filter_In in Inside as [In Check];destruct(Marks k In) as [v [V B]].
exists v;split;[rewrite(mark_preserved_sound k p Check s t r Run Ok);exact V|].
apply(capture_earlier _ _ _ (evaluate_clock _ _ _ _ Run) B).
Qed.
Lemma retained_binding names k (s t:state 64 F) v:mark_values names s ->clock t<=clock s ->
mark_values(erase_mark k names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Marks C x Inside;apply filter_In in Inside as [In Dif];apply Bool.negb_true_iff in Dif.
destruct(Marks x In) as [w [W B]];exists w;split;[|exact(capture_earlier _ _ _ C B)].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|N];[subst;rewrite (proj2(bool_decide_spec _) eq_refl) in Dif;discriminate|exact W].
Qed.
Local Opaque guest_table evaluate.
Lemma captured_binding names k sh f args q (s t:state 64 F) b ls rt v:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->mark_values names s ->
Qz7e.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
mark_values(capture_mark k f args names)(set_var k v(set_locals(locals s)t)).
Proof.
intros Code Site Marks (vs & Args & L & Clock) Run.
pose proof(evaluate_clock _ _ _ _ Run) as Spent;change(clock t<=clock s-1) in Spent.
assert(Le:clock t<=clock s) by lia;unfold capture_mark.
destruct(bool_decide(f=strlit "heap_mark")) eqn:Name;[|exact(retained_binding _ _ _ _ _ Marks Le)].
apply bool_decide_spec in Name;subst f;destruct args as [|a args];[|exact(retained_binding _ _ _ _ _ Marks Le)].
change(Some []=Some vs) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,heap_mark_entry in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in Run;cbn [function_body guestFn_heap_mark body evaluate_body eval lookup_kvar globals set_locals dec_clock set_clock] in Run.
destruct(FLOOKUP(globals s)(strlit "heap_ptr")) as [w|] eqn:W;[|discriminate Run].
destruct(_<=?_) in Run;[injection Run as <- _|discriminate Run].
intros x In;destruct(decide(x=k)) as [->|Ne].
- exists w;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
exists s,k,sh,q;split;[exact Site|split;[change(clock t<clock s);lia|exact W]].
- apply(retained_binding names k s t w Marks Le x);apply filter_In;split;[destruct In as [Eq|In];congruence || assumption|].
apply Bool.negb_true_iff;destruct(bool_decide(x=k)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity].
Qed.
End Marks.
End Qz317.

Module Qz318.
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
Import Qz1ad Qz316 Qz317 Qz1d.
Lemma reflected_mark_callee f ps p sh:
FLOOKUP guest_table f=Some(ps,(p,sh)) ->check_marks [] p=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(p,sh)) ->check_marks [] p=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_heap_releases_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma mark_entry_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz7e.entry_call s f args b ls sh ->check_marks [] b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];exact(reflected_mark_callee _ _ _ _ D).
Qed.
Lemma marks_idempotent p names:surviving_marks p(surviving_marks p names)=surviving_marks p names.
Proof. unfold surviving_marks;induction names as [|x xs IH];[reflexivity|];cbn;destruct(mark_preserved x p) eqn:E;cbn;rewrite ?E,IH;reflexivity. Qed.
Section Paths.
Context {F:Type} (start:state 64 F).
Variable root:prog 64.
Hypothesis root_checked:check_marks [] root=true.
Lemma decremented_marks names s:mark_values root start names s ->mark_values root start names (dec_clock s).
Proof.
intros H k In;destruct(H k In) as [v [V Before]];exists v;split;[exact V|].
apply(capture_earlier root start (clock s));[cbn [clock dec_clock set_clock];lia|exact Before].
Qed.
Theorem reached_heap_marks (p:prog 64) s:code start=guest_table ->reached root start p s ->
exists names,check_marks names p=true /\mark_values root start names s.
Proof.
intros C Site;induction Site.
- exists [];split;[exact root_checked|apply no_marks].
- destruct IHSite as (names & Syn & Marks);pose proof(path_code _ _ C _ _ Site) as Code.
destruct H;cbn [check_marks] in Syn.
+ exists(erase_mark x names);split;[exact Syn|];apply(retained_binding root start names x s s val Marks (N.le_refl _)).
+ exists names;apply andb_true_iff in Syn;tauto.
+ exists(surviving_marks p names);apply andb_true_iff in Syn;split;[tauto|exact(marked_local_result root start names s u p None Marks H I)].
+ exists names;apply andb_true_iff in Syn;destruct(negb _);tauto.
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists [];split;[exact(mark_entry_checked s _ _ _ _ _ Code H)|apply no_marks].
+ exists(surviving_marks p names);split;[exact Syn|];apply decremented_marks.
intros x In;apply filter_In in In as [In _];exact(Marks x In).
+ exists(surviving_marks p names);split;[cbn [check_marks];rewrite marks_idempotent;exact Syn|].
apply(marked_local_result root start names (dec_clock s) u p r (decremented_marks names s Marks) H2);destruct H3 as [->| ->];exact I.
+ exists(erase_mark key names);apply andb_true_iff in Syn as [_ Syn];split;[exact Syn|].
pose proof(evaluate_clock _ _ _ _ H0) as Cl;change(clock u<=clock s-1) in Cl.
exact(retained_binding root start names key s u exn Marks ltac:(lia)).
+ exists(capture_mark key f args names);apply andb_true_iff in Syn;split;[tauto|].
eapply(captured_binding root start);eassumption.
Qed.
Lemma heap_release_argument s args b ls sh names:
check_release(strlit "heap_release")args names=true ->mark_values root start names s ->
Qz7e.entry_call s (strlit "heap_release") args b ls sh ->code s=guest_table ->
forall w,has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start (clock s)(ValWord w).
Proof.
intros Check Values (vs & A & Lookup & _) Code w Arg.
unfold check_release in Check;destruct(decide(strlit "heap_release"=strlit "heap_release"));[|contradiction].
destruct args as [|a [|aa tail]];try discriminate Check;destruct a;try discriminate Check;destruct v;try discriminate Check.
apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst x.
destruct(Values _ In) as [v [V Before]];cbn [OPT_MMAP eval] in A;rewrite V in A;injection A as <-.
unfold lookup_code in Lookup;rewrite Code,heap_release_entry in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold has_word in Arg;cbn [locals set_locals list.ZIP list.MAP List.map] in Arg;rewrite FLOOKUP_FUPDATE_LIST in Arg.
change(Some v=Some(ValWord w)) in Arg;injection Arg as ->;exact Before.
Qed.
Theorem reached_release_argument kind args s b ls sh w:
code start=guest_table ->reached root start(Call kind(strlit "heap_release")args)s ->
Qz7e.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
refine(heap_release_argument s args b ls sh names _ Values Entry (path_code _ _ C _ _ Site) w Arg).
destruct kind as [[dst [[tag [key handler]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
Qed.
Theorem reached_bound_release_argument k shape args q s b ls sh w:
code start=guest_table ->reached root start(DecCall k shape(strlit "heap_release")args q)s ->
Qz7e.entry_call s (strlit "heap_release") args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->captured_before root start(clock s)(ValWord w).
Proof.
intros C Site Entry Arg;destruct(reached_heap_marks _ _ C Site) as (names & Syn & Values).
apply andb_true_iff in Syn as [Checked _].
exact(heap_release_argument s args b ls sh names Checked Values Entry (path_code _ _ C _ _ Site) w Arg).
Qed.
End Paths.
End Qz318.

Module Qz319.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz5f.
Open Scope N_scope.

Import Qz1ad Qz4b Qz2f6 Qz2f9 Qz318 Qz317 Qz316 Qz7e.
Local Opaque evaluate guest_table.
Definition heap_in_range {F} (s:state 64 F):=exists hp,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\valid_heap_mark hp.
Lemma heap_capture_valid {F} root (start s:state 64 F) w:
(forall st k sh tail,reached root start(DecCall k sh(strlit "heap_mark")[] tail)st ->
clock s<clock st ->heap_in_range st) ->captured_before root start(clock s)(ValWord w) ->valid_heap_mark w.
Proof.
intros H (st & k & sh & tail & Visit & Earlier & Value).
destruct(H _ _ _ _ Visit Earlier) as (hp & V & Range);rewrite V in Value;injection Value as ->;exact Range.
Qed.
Definition heap_writers:=map strlit ["mem_init";"alloc";"heap_release"].
Lemma heap_allocation_range {F} (s t:state 64 F) bytes value:code s=guest_table ->
has_word s(strlit "n")bytes ->heap_in_range s ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return value),t) ->
heap_in_range t.
Proof.
intros C Narg (hp & H & Lo & Cap & Align) E.
destruct(heap_alloc_return _ _ _ _ C Narg E) as (p & P & Room & Upper & _ & _ & G).
rewrite H in P;injection P as <-;specialize(Room Cap);exists(heap_next hp bytes);split.
- rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold valid_heap_mark;split;[lia|split;[exact Upper|apply aligned_align]].
Qed.
Lemma heap_release_range {F} (s t:state 64 F) w v:has_word s(strlit "m")w ->
valid_heap_mark w ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma heap_exception_range {F} (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->heap_in_range s ->
evaluate(p,s)=(Some(Exception tag v),t) ->heap_in_range t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Local Opaque guest_table evaluate.
Lemma heap_writer_return {F} (s t:state 64 F) f args b ls sh v:
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->heap_in_range s ->
(f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->valid_heap_mark w) ->
evaluate(b,set_locals ls s)=(Some(panSem.Return v),t) ->heap_in_range t.
Proof.
intros Listed Entry Code Base R Saved Run;cbn [heap_writers List.map List.In] in Listed.
destruct Listed as [<-|[<-|[<-|[]]]].
- assert(D:FLOOKUP guest_table(strlit "mem_init")=Some([],(function_body guestFn_mem_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Entry;rewrite D in Entry;destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate Entry].
destruct(init_arenas (set_locals ls s) t v Base Run) as (hp & fp & sp & (P & _) & Lo & Hi & _ & _ & _ & A & _).
exists hp;exact(conj P(conj Lo(conj Hi A))).
- assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Entry) as (n & _ & NArg & ->).
exact(heap_allocation_range (set_locals ls s)t n v Code NArg R Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Entry) as (m & _ & M & ->).
exact(heap_release_range (set_locals ls s)t m v M (Saved eq_refl m M) Run).
Qed.
End Qz319.

Module Qz31a.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Definition heap_resumes {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition heap_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->heap_in_range s ->heap_in_range t.
Definition heap_child_posts {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->heap_post lower q u.
Definition writes_other_heap p:=keeps_key (strlit "heap_ptr")(fun _=>true)p.
Lemma same_heap_range {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
heap_in_range s ->heap_in_range t.
Proof. intros E (hp & H & B);exists hp;rewrite E;auto. Qed.
Lemma heap_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
heap_in_range s ->heap_in_range(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_heap_range;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table heap_in_range.
Theorem heap_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->heap_child_posts lower (Call kind f args)s ->
heap_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply heap_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem heap_binding_post {F} lower key shape f args q (s:state 64 F):
heap_child_posts lower (DecCall key shape f args q)s ->heap_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
End Qz31a.

Module Qz31b.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Qz31a.
Lemma no_callees_checked k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma elementary_heap_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->heap_post lower p s.
Proof. intros C Q r t E _ _;apply same_heap_range;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem heap_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->heap_child_posts lower p s ->heap_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_heap_post;[exact C|exact Q]|apply heap_call_post;assumption|apply heap_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End Qz31b.

Module Qz31c.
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
Import Qz1ad Qz316 Qz317 Qz1d.
Import Qz318 Qz319 Qz2b8.
Lemma child_clock_bound {F} p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(child_decreases _ _ _ _ Step);unfold eval_lt in *;cbn [fst snd] in *;lia.
Qed.
Lemma path_clock_bound {F} root (start:state 64 F) p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(child_clock_bound _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition heap_release_call (p:prog 64) args:=match p with
|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition releases_in_range_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
Qz7e.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->valid_heap_mark w.
Definition heap_at_captures_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->heap_in_range s.
Lemma release_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
heap_at_captures_from(lower+1) ->releases_in_range_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
apply(heap_capture_valid root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem all_release_values_valid:
code start=guest_table ->check_marks [] root=true ->
(forall lower,releases_in_range_from lower ->heap_at_captures_from lower) ->
releases_in_range_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->releases_in_range_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(release_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
End Induction.
End Qz31c.

Module Qz31d.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Import Parameters.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Qz3 Qz31a Qz2f9 Qz2f6.
Fixpoint writer_exit_check (normal:bool) (p:prog 64):bool:=match p with
|panLang.Skip|Assign _ _ _|Call(Some(None,None)) _ _=>normal
|panLang.Return _=>true
|Seq a b=>writer_exit_check true a &&writer_exit_check normal b
|Dec _ _ _ b=>writer_exit_check normal b
|If _ a b=>writer_exit_check normal a &&writer_exit_check normal b
|_=>false end.
Definition allowed_exit {a} normal (r:option(result a)):=match r with
|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate guest_table.
Lemma writer_exit_sound {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->allowed_exit normal r.
Proof.
induction p;intros ok Q st t r Run;cbn [writer_exit_check] in Q;try discriminate Q;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- injection Run as <- <-;exact Q.
- destruct(eval st e) as [val|];[|injection Run as <- <-;exact I];destruct(bool_decide _);[|injection Run as <- <-;exact I].
destruct(evaluate(p,_)) as [res u] eqn:B;injection Run as <- <-;exact(IHp _ Q _ _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;exact Q || exact I.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[x|] u] eqn:L.
+ injection Run as <- <-;pose proof(IHp1 _ A _ _ _ L) as H;destruct x;exact H.
+ exact(IHp2 _ B _ _ _ Run).
- apply andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;exact I].
destruct(negb _);[exact(IHp1 _ A _ _ _ Run)|exact(IHp2 _ B _ _ _ Run)].
- destruct o as [[[dest|][handler|]]|];try discriminate Q.
destruct(OPT_MMAP _ _);[|injection Run as <- <-;exact I];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|injection Run as <- <-;exact I].
destruct(clock st=?0);[injection Run as <- <-;exact I|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as [[x|] u];[destruct x|];try destruct(negb _) in Run;injection Run as <- <-;exact Q || exact I.
- destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;exact I.
Qed.
Lemma writer_exits f ps p sh:List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn [heap_writers List.map List.In] in Listed;destruct Listed as [<-|[<-|[<-|[]]]].
all: lazymatch goal with |- FLOOKUP guest_table ?name = _ -> _ =>
let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release) end in
let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP guest_table name=Some(ps,(function_body b,rt))) by
(eexists;exists One;vm_compute;reflexivity);destruct D as (params0 & rt0 & D);rewrite D;intros [= <- <- <-];reflexivity end.
Qed.
Lemma writer_heap_post {F} lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->base_addr s=n2w sourceBase ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->Qz1ad.valid_heap_mark w) ->
heap_post lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(heap_writer_return s t f args body ls sh v In Lookup C Base Range (Marks _) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(heap_exception_range (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qz31d.

Module Qz31e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qz2f5 Qz5 Qz2b7 Qz3.
Open Scope N_scope.
Definition arena_writers k:=map fst (filter (fun item=>negb(keeps_key k (fun _=>true) (fst(snd(snd item))))) (functions guestAst)).
Example writer_lists:
(arena_writers(strlit "heap_ptr"),arena_writers(strlit "frame_mem_ptr"),arena_writers(strlit "scratch_ptr"))=
(map strlit ["mem_init";"alloc";"heap_release"],map strlit ["mem_init";"frame_mem_alloc";"frame_mem_release"],
map strlit ["mem_init";"scratch_alloc";"scratch_release"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma direct_writer_or_keeps k f ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->List.In f(arena_writers k) \/keeps_key k (fun _=>true) body=true.
Proof.
intro L;destruct(keeps_key k (fun _=>true) body) eqn:K;[right;reflexivity|left].
unfold arena_writers;apply in_map_iff;exists(f,(ps,(body,rt)));split;[reflexivity|apply filter_In;split;[|cbn [fst snd];rewrite K;reflexivity]].
unfold guest_table in L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(alist.ALOOKUP _ _) as [x|] eqn:A;[|discriminate].
injection L as ->;apply alist.ALOOKUP_In in A;apply List.in_rev in A;exact A.
Qed.
End Qz31e.

Module Qz31f.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Definition calls_here (p:prog 64) f args:=match p with
|Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Definition enters_heap_writer {F} p (s:state 64 F) q u:=exists f args ls sh,
List.In f heap_writers /\calls_here p f args /\entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Local Opaque guest_table evaluate arena_writers.
Lemma heap_function_class f ps q rt:FLOOKUP guest_table f=Some(ps,(q,rt)) ->
List.In f heap_writers \/writes_other_heap q=true.
Proof.
intro D;destruct(direct_writer_or_keeps (strlit "heap_ptr") f ps q rt D) as [Writer|Safe];[left|right;exact Safe].
pose proof(f_equal (fun z=>fst(fst z)) writer_lists) as H;cbn [fst] in H;rewrite H in Writer;exact Writer.
Qed.
Lemma heap_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->entry_call s f args q ls sh ->code s=guest_table ->
writes_other_heap q=true \/enters_heap_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(heap_function_class _ _ _ _ D) as [Writer|Normal];[right;exists f,args,ls,sh;auto|auto].
Qed.
Lemma heap_child_class {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->writes_other_heap p=true ->
writes_other_heap q=true \/enters_heap_writer p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q];cbn [writes_other_heap keeps_key] in Q.
all:try solve[left;apply andb_true_iff in Q;tauto|left;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- left;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Lemma path_base_address {F} root (start:state 64 F) p s:reached root start p s ->base_addr s=base_addr start.
Proof.
intro Path;induction Path;[reflexivity|];rewrite <-IHPath;destruct H;try reflexivity.
all:match goal with R:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R)))))) end.
Qed.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis C:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Lemma reached_writer_post p s q u:reached root start p s ->enters_heap_writer p s q u ->heap_post lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ C _ _ Site) as Code;pose proof L as Lookup;rewrite Code in Lookup.
refine(writer_heap_post lower f vs q ls sh (dec_clock s) In Lookup Code (eq_trans(path_base_address _ _ _ _ Site) Base) _).
intros Low -> w M;refine(Releases p s args q ls sh w Site _ _ _ M).
- destruct p;exact Here.
- change(lower<=clock s-1) in Low;lia.
- exists vs;auto.
Qed.
Theorem heap_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->heap_post lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ C _ _ Site) as Code;apply(heap_step_post lower p s Code Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge Code Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post _ _ _ _ Site W).
Qed.
End Post.
End Qz31f.
