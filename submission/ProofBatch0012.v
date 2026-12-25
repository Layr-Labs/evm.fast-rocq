From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0006 ProofBatch0005 ProofBatch0008 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0004 ProofBatch0011 ProofBatch0007.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.list.src.list Require extra.

Module Qz180.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz151 Qz152 Qz32 Qz14e Qz150 Qz2d Qz14f Qzf Qz12f Qz80 Qz0.
Definition before_diff_test:exp 64:=Cmp NotLower (Var Local(strlit "b")) (Var Local(strlit "d")).
Lemma before_diff_eval {F} (s:state 64 F) b d:
has_word s (strlit "b") b -> has_word s (strlit "d") d ->
eval s before_diff_test=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1)).
Proof.
intros B D;cbn [before_diff_test eval];rewrite B,D;cbn [ValWord word_cmp].
change (Some(ValWord(if negb(word_lo b d) then (n2w 1:word 64) else n2w 0))=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1))).
rewrite word_lo_w2n;destruct (w2n b<?w2n d);reflexivity.
Qed.
Lemma insertion_child_step {F} (s t:state 64 F) nodes i d b l h r :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "d") d ->
valid_field s nodes i 24 b -> (w2n b<w2n d -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(insert_body,s)=(r,t) -> repeats_loop r=true ->
w2n b<w2n d /\
(t=set_var (strlit "n") (ValWord l) (set_var (strlit "p") (ValWord i) s) \/
t=set_var (strlit "n") (ValWord h) (set_var (strlit "p") (ValWord i) s)).
Proof.
intros B I D (V & Dom) Links E Repeats.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct (N.ltb_spec (w2n b) (w2n d)) as [Lower|Stop].
all:cbn [ValWord] in Body.
2:{ change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct (Links Lower) as [(Vl & Dl)(Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Ii:has_word inner (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
rewrite Ii in Body;destruct (is_valid_value _ _ _ _) in Body;[|injection Body as <- <-;discriminate Repeats].
set (child:=set_var (strlit "p") (ValWord i) inner).
change (set_kvar Local (strlit "p") (ValWord i) inner) with child in Body.
assert (N:has_word child (strlit "nodes") nodes) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]).
assert (J:has_word child (strlit "n") i) by (apply bind_other;[discriminate|exact Ii]).
rewrite (evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
lazymatch type of Body with context[eval ?st ?g]=>destruct (eval st g) as [[[v]| | ]|] in Body end;try (injection Body as <- <-;discriminate Repeats).
destruct (negb _) in Body.
- left;pose proof(take_child _ _ child z _ r (node_read child nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_two;discriminate.
- right;pose proof(take_child _ _ child z _ r (node_read child nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_two;discriminate.
Qed.
End Qz180.

Module Qz181.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Definition bit_position:exp 64:=Op Add [Panop Mul [Var Local(strlit "i");Const(n2w 8)];Var Local(strlit "j")].
Lemma bit_position_value {F} (s:state 64 F) i j :
has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
eval s bit_position=Some(ValWord(n2w(i*8+j))).
Proof.
intros I J;cbn [bit_position eval extra.OPT_MMAP];rewrite I,J.
change (Some(ValWord(((n2w i:word 64)*n2w 8)+(n2w j+n2w 0))%w)=Some(ValWord(n2w(i*8+j)))).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma bit_body_return {F} (s t:state 64 F) i j v:
has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w(i*8+j)).
Proof.
intros I J E;let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] in E end;try discriminate E;destruct (negb _) in E.
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body] in E;fold bit_position in E;rewrite (bit_position_value _ _ _ I J) in E;destruct (_<=?_) in E;try discriminate E;congruence.
- rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval _ _) in E;try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
Qed.
Lemma bit_loop_result {F} (s t:state 64 F) i j v:
j<=8 -> has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(While bit_guard bit_body,s)=(Some(panSem.Return v),t) -> exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
remember (clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> j Bound I J E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s bit_guard=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 j);[lia|].
change (9223372036854775808<=?8) with false.
destruct (N.ltb_spec j 8), (Z.ltb_spec (Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec j 8) as [Go|];[|discriminate E].
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof (counter_effect_sound (strlit "i") bit_body 0 eq_refl (dec_clock s) _ I) as Keep.
pose proof (counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
destruct (evaluate(bit_body,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;cbn [effect_post] in Keep,Step;try contradiction.
- assert (v0=v) by congruence;subst v0;exists j;split;[exact Go|exact(bit_body_return (dec_clock s) u i j v I J B)].
- pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite (proj1 WORD_ADD_0) in Keep;rewrite word_add_n2w in Step;
exact(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) Keep Step E).
Qed.
Lemma diff_body_result {F} (s t:state 64 F) i v :
has_word s (strlit "i") (n2w i) -> evaluate(diff_body,s)=(Some(panSem.Return v),t) ->
exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
intros I E;rewrite diff_structure in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (x & final & _ & Run & _).
set (pre:=set_var (strlit "x") x s) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(If branch_guard bit_search panLang.Skip,pre)) as [[r|] u] eqn:B;
[injection Run as -> _|unfold advance_byte in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) in Run;try discriminate Run;destruct (is_valid_value _ _ _ _) in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;destruct (eval pre branch_guard) as [[[w]| | ]|] in B;try discriminate B.
destruct (negb _) in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct (returned_decl _ _ _ _ _ _ _ B) as (zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>apply (bit_loop_result st z i 0 v);[lia| | |exact Loop] end;
unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
Lemma no_loop_break {F} g p (s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] in E;try discriminate E;destruct (negb _) in E;[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;exact(IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma diff_body_no_break {F} (s t:state 64 F):evaluate(diff_body,s)<>(Some panSem.Break,t).
Proof.
intro E;rewrite diff_structure,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval _ _) in E;try discriminate E;destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [out u] eqn:R in E end.
injection E as -> _;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
destruct (eval _ _) as [[[w]| | ]|] in R;try discriminate R;destruct (negb _) in R.
- unfold bit_search in R;rewrite (evaluate_eqn (Dec _ _ _ _)) in R;cbn [evaluate_body eval] in R;destruct (bool_decide _) in R;try discriminate R.
lazymatch type of R with context[evaluate(While ?g ?p,?st)]=>destruct (evaluate(While g p,st)) as [[o|] z] eqn:Loop in R end.
+ injection R as -> _;exact(no_loop_break _ _ _ _ Loop).
+ unfold advance_byte in R;rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body] in R;destruct (eval _ _) in R;try discriminate R;destruct (is_valid_value _ _ _ _) in R;discriminate R.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R;unfold advance_byte in R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct (eval _ _) in R;try discriminate R;destruct (is_valid_value _ _ _ _) in R;discriminate R.
Qed.
Definition diff_scan_result {F} (t:state 64 F) size (r:option(panSem.result 64)):=match r with
| None=>has_word t (strlit "key_len") (n2w size)
| Some(panSem.Return v)=>exists i,i<size*8 /\ v=ValWord(n2w i)
| _=>True end.
Lemma diff_loop_range {F} (s t:state 64 F) size i r :
i<=size -> size<dimword 64 -> cursor s (strlit "i") (strlit "key_len") i size ->
evaluate(While diff_guard diff_body,s)=(r,t) -> diff_scan_result t size r.
Proof.
remember (clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> i Bound Fit [I L] E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s diff_guard=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec i size) as [Go|Done].
2:{ injection E as <- <-;exact L. }
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact Logic.I|apply N.eqb_neq in Z].
pose proof (diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
pose proof (diff_effect (F:=F) (strlit "key_len") (fun w=>w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_keep (strlit "key_len") advance_byte eq_refl) (dec_clock s) _ L) as Stable.
destruct (evaluate(diff_body,dec_clock s)) as [[o|] u] eqn:B;[destruct o|];try contradiction;
try solve [injection E as <- <-;exact Logic.I].
- exact(False_ind _ (diff_body_no_break _ _ B)).
- injection E as <- <-;destruct (diff_body_result (dec_clock s) u i _ I B) as (b & Low & V);exists (i*8+b);split;[lia|exact V].
- rewrite word_add_n2w in Inc;pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl.
exact(IH (clock u) ltac:(lia) u eq_refl (i+1) ltac:(lia) Fit (conj Inc Stable) E).
Qed.
Theorem first_difference_result {F} (s t:state 64 F) size ret:
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<=size*8.
Proof.
intros L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;destruct (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as (index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- pose proof (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as Len;change (has_word v (strlit "key_len") (n2w size)) in Len.
rewrite evaluate_eqn in Body;cbn [evaluate_body eval extra.OPT_MMAP] in Body;rewrite Len in Body;change ((Some(panSem.Return (ValWord((n2w size:word 64)*n2w 8)%w)),empty_locals v)=(Some(panSem.Return ret),u)) in Body.
injection Body as <- _;eexists;split;[reflexivity|change (w2n((n2w size:word 64)*n2w 8)%w<=size*8);rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;lia].
Qed.

Import Qz157 Qz34 Qz150.
Import Qz14b Qz54.
End Qz181.

Module Qz182.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Definition table_slot (offset:N):exp 64:=panLang.Load One (Op Add [Var Local(strlit "t");Const(n2w offset)]).
Definition insertion_setup tail:=Dec (strlit "nodes") One (table_slot 40)
(Dec (strlit "p") One (Const(n2w 0)) (Dec (strlit "n") One (table_slot 56) (Seq insert_loop tail))).


Definition walk_entry {F} (s:state 64 F) nodes root:=set_var (strlit "n") (ValWord root)
(set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)).



Import Qz181.
End Qz182.

Module Qz183.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz16b Qz169 Qz157 Qz12f Qz80 Qz0 Qz167.
Definition insertion_allocations:=site [nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;right_seq] (function_body guestFn_htab_set).
Definition insertion_internal:=match insertion_allocations with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition insertion_relink:=match insertion_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End Qz183.

Module Qz184.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Definition header_frame {F} (s t:state 64 F) tab :=
locals t=locals s /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Lemma header_frame_store {F} (s t:state 64 F) tab a e addr value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val value) ->
w2n tab+88<=w2n addr ->
evaluate(Store a e,s)=(None,t) -> header_frame s t tab.
Proof.
intros A V Below Run;split;[exact(proj1(store_keeps_bindings _ _ _ _ Run))|split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|]].
intros off Low;unfold gas_cell;apply (store_scalar_other _ _ _ _ _ _ A V Run);intro Eq.
apply (f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by (pose proof(w2n_lt addr);lia);lia.
Qed.
Lemma leaf_node_header_store {F} (s t:state 64 F) tab nodes order idx cap off e value:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n off<32 ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
eval s e=Some(Val value) ->
evaluate(Store (node_field_address (strlit "n") off) e,s)=(None,t) -> header_frame s t tab.
Proof.
intros (Low & Nodes & End) I O B Id V Run.
apply (header_frame_store _ _ _ _ _ _ _ (node_field_eval _ _ _ _ off B Id) V);[|exact Run].
rewrite (bounded_node_field _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact I|exact O].
Qed.
Lemma leaf_order_header_store {F} (s t:state 64 F) tab nodes order idx pos cap:
array_ranges tab nodes order cap -> w2n pos<=cap ->
eval s (table_arg 48)=Some(ValWord order) -> has_word s (strlit "pos") pos ->
has_word s (strlit "n") idx -> evaluate(Store order_address (Var Local(strlit "n")),s)=(None,t) ->
header_frame s t tab.
Proof.
intros (Low & Nodes & End) P O Pos I Run.
apply (header_frame_store _ _ _ _ _ _ _ (order_address_eval _ _ _ O Pos) (I:eval s (Var Local(strlit "n"))=Some(ValWord idx)));[|exact Run].
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change (w2n(n2w 8:word 64)) with 8.
change (dimword 64) with 18446744073709551616;change (w2n heap_limit) with 2952790016 in End;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma leaf_mark_frame {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall off,off<88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros Layout Ix Bound T B I K P Dom Old Run off Low Diff;rewrite leaf_mark_shape in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (leaf_node_header_store s u tab nodes order idx cap (n2w 24) _ _ Layout Ix ltac:(reflexivity) B I Bits Mark) as (L1 & D1 & H1).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at u tab);[unfold has_word;rewrite L1;exact T|rewrite D1;exact Dom|rewrite H1 by reflexivity;exact Old]. }
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (leaf_order_header_store u v tab nodes order idx pos cap Layout Bound Ord
ltac:(unfold has_word;rewrite L1;exact P) ltac:(unfold has_word;rewrite L1;exact I) Index) as (L2 & D2 & H2).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite L2,L1;exact T).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite L2,L1;exact P).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;try discriminate End;injection End as _ <-.
change (memory z (tab+n2w off)%w=gas_cell s tab off);rewrite Other;[change (gas_cell v tab off=gas_cell s tab off);rewrite H2,H1 by exact Low;reflexivity|].
intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity].
Qed.

Definition leaf_table_slot {F} (s:state 64 F) tab off value:=
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word value.
Lemma leaf_mark_writes_length {F} (s t:state 64 F) tab pos ret :
has_word s (strlit "t") tab -> has_word s (strlit "pos") pos ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) -> leaf_table_slot t tab 24 (pos+n2w 1)%w.
Proof.
intros T P Run;rewrite leaf_mark_shape in Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & First & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (v & Next & Tail2).
destruct(return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct(store_keeps_bindings _ _ _ _ First) as [Lu _];destruct(store_keeps_bindings _ _ _ _ Next) as [Lv _].
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv,Lu;exact T).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv,Lu;exact P).
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (Dom & New & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Count)) as Dz.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;try discriminate End;destruct(_<=?_) in End;try discriminate End;injection End as _ <-.
split;[change (memaddrs z (tab+n2w 24)%w);rewrite Dz;exact Dom|exact New].
Qed.

Theorem leaf_after_copy_result {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (pos+n2w 1)%w /\ forall off,off<88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
split.
{ change (leaf_table_slot fin tab 24 (pos+n2w 1)%w).
eapply (leaf_mark_writes_length endst fin tab pos ret);[unfold has_word;rewrite Le;apply bind_other;[discriminate|exact Tz]|unfold has_word;rewrite Le;exact P|exact Mark]. }
intros off Low Diff.
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert (Keep:forall f,f<88 -> f<>24 -> gas_cell fin tab f=gas_cell endst tab f).
{ eapply (leaf_mark_frame endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold has_word;rewrite Le;
first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change (gas_cell fin tab off=gas_cell s tab off);rewrite Keep,He by assumption;change (gas_cell z tab off=gas_cell s tab off);rewrite Hz,Hu by assumption;reflexivity.
Qed.
End Qz184.

Module Qz185.
Import Base Classical.
Import finite_map.
Import panLang.
Import panSem.
Import Qz5 Qz157 Qz80 Qzc Qz10 Qz18.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition binding_reaches {F} (s cont:state 64 F) key f es :=
exists vs b ls sh val z,extra.OPT_MMAP(eval s) es=Some vs /\
lookup_code(code s) f vs=Some(b,(ls,sh)) /\ evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
cont=set_var key val (set_locals(locals s) z).


Lemma binding_preserves_mapping {F} (s cont:state 64 F) key f es:
mapped s -> binding_reaches s cont key f es -> mapped cont.
Proof.
intros M (vs & b & ls & sh & val & z & Args & Lookup & Call & ->).
exact (mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Call M).
Qed.
End Qz185.

Module Qz186.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Definition allocation_field f:=f=8 \/ f=64 \/ f=72 \/ f=80.
Definition leaf_header_separation {F} (s:state 64 F) tab idx :=
forall (entry z pre fin:state 64 F) ret,
evaluate(function_body guestFn_htab_new_node,entry)=(Some(panSem.Return (ValWord idx)),z) ->
code entry=code s -> has_word entry (strlit "t") tab -> memaddrs entry=memaddrs s ->
memory entry=memory s -> globals entry=globals s -> pre=set_var (strlit "n") (ValWord idx) (set_locals(locals s) z) ->
evaluate(leaf_after_node,pre)=(Some(panSem.Return ret),fin) ->
forall field,allocation_field field -> gas_cell fin tab field=gas_cell pre tab field.
Lemma allocated_leaf_header {F} (s t:state 64 F) tab heap next cap stride ret :
code s=guest_table -> has_word s (strlit "t") tab ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> leaf_header_separation s tab next ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_header t tab (n2w 0) (next+n2w 1)%w (next_capacity next cap) stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Frame Run.
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & idx & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (unused_allocation_header entry z tab heap next cap stride idx Code eq_refl Head Hp Low Lim Small Fit Large Node) as (-> & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
intros off val Case;destruct (After off val Case) as (D & V);split.
- change (memaddrs fin (tab+n2w off)%w);rewrite (proj1(evaluate_invariants _ _ _ _ Tail));exact D.
- change (gas_cell fin tab off=panSem.Word val);rewrite (Frame entry z pre fin ret Node eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Tail);[exact V|].
unfold allocation_field;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];auto.
Qed.
End Qz186.

Module Qz187.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Definition leaf_array_layout {F} (s:state 64 F) tab (idx:word 64) size stride keys nodes order pos cap:=
array_ranges tab nodes order cap /\ w2n idx<=cap /\ w2n pos<=cap /\
w2n tab+88<=w2n keys /\ w2n keys+w2n idx*stride+size<=w2n nodes /\
size+32<dimword 64 /\
leaf_table_slot s tab 0 (n2w size) /\ leaf_table_slot s tab 8 (n2w stride) /\
leaf_table_slot s tab 32 keys /\ leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 24 pos /\ leaf_table_slot s tab 48 order.
Theorem leaf_construction_header_result {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (pos+n2w 1)%w /\ forall off,off+8<=88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct (leaf_after_copy_result u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores) as (New & Frame).
split;[exact New|intros off Fit Diff;pose proof (Frame off ltac:(lia) Diff) as End].
change (gas_cell fin tab off=gas_cell s tab off);rewrite End,Hu by exact Fit;reflexivity.
Qed.
Theorem leaf_construction_header_frame {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall off,off+8<=88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof. intros C T I V L E;exact (proj2 (leaf_construction_header_result _ _ _ _ _ _ _ _ _ _ _ _ _ C T I V L E)). Qed.


Lemma leaf_layout_transfer {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap:
memaddrs t=memaddrs s -> (forall off,off<64 -> gas_cell t tab off=gas_cell s tab off) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
leaf_array_layout t tab idx size stride keys nodes order pos cap.
Proof.
intros Dom Keep (Layout & Ix & P & Low & Room & Small & A & B & C & D & E & G).
assert (S:forall off w,off<64 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros f w Fit [Valid Value];split;[rewrite Dom|rewrite Keep by exact Fit];assumption. }
unfold leaf_array_layout;repeat first [assumption|solve [eapply S;[reflexivity|assumption]]|split].
Qed.
Theorem in_capacity_leaf_separated {F} (s:state 64 F) tab idx size stride keys nodes order pos cap value:
code s=guest_table -> has_word s (strlit "t") tab -> FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
cap<dimword 64 -> node_header s tab (n2w 0) idx cap stride ->
leaf_array_layout s tab idx size stride keys nodes order pos cap -> leaf_header_separation s tab idx.
Proof.
intros Code T V Fit Head Layout entry z pre fin ret Node C Te Dom Mem Gl -> Tail field Field.
assert (H:unused_node_header entry tab idx (n2w cap)).
{ intros off w Case;destruct (Head off w ltac:(destruct Case as [A|[A|A]];auto)) as (D & W).
split;[rewrite Dom|unfold gas_cell in *;rewrite Mem];assumption. }
assert (Ix:w2n idx<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by exact Fit;exact(proj1(proj2 Layout))).
destruct (allocate_unused_node entry z tab idx (n2w cap) _ Te H Ix Node) as (_ & _ & Outside).
set (pre:=set_var (strlit "n") (ValWord idx) (set_locals(locals s) z)) in *.
assert (Post:leaf_array_layout pre tab idx size stride keys nodes order pos cap).
{ apply (leaf_layout_transfer s pre);[change (memaddrs z=memaddrs s);rewrite (proj1(evaluate_invariants _ _ _ _ Node));exact Dom| |exact Layout].
intros off B;change (memory z (tab+n2w off)%w=memory s (tab+n2w off)%w);rewrite Outside,Mem;[reflexivity|].
intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity]. }
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply (leaf_construction_header_frame pre fin tab idx size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Post Tail);unfold allocation_field in Field;lia.
Qed.
End Qz187.

Module Qz188.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Definition relocated_arrays {F} (s:state 64 F) tab keys cap stride:=
exists nodes order,array_ranges tab nodes order (2*cap) /\
w2n tab+88<=w2n keys /\ w2n keys+(2*cap+1)*stride<=w2n nodes /\
gas_cell s tab 32=panSem.Word keys /\ gas_cell s tab 40=panSem.Word nodes /\
gas_cell s tab 48=panSem.Word order.
Lemma relocated_array_stages {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_stage (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result).
destruct (relocation_stage (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2).
destruct (relocation_stage (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocated_arrays {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_array_stages st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz188.

Module Qz189.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Lemma grow_call_arrays {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocated_arrays entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Definition growth_leaf_slots {F} (s:state 64 F) tab size pos:=
leaf_table_slot s tab 0 (n2w size) /\ leaf_table_slot s tab 24 pos /\
forall f,f=32 \/ f=40 \/ f=48 -> memaddrs s (tab+n2w f)%w.
Lemma grow_call_leaf_layout {F} (s t:state 64 F) tab heap idx size stride pos cap:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
growth_leaf_slots s tab size pos -> w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(grow_call,s)=(None,t) ->
exists nodes order,leaf_array_layout t tab idx size stride heap nodes order pos (2*cap).
Proof.
intros Code T Head Low Lim Fit Large ((Dlen & Len) & (Dpos & Pos) & Dom) Ix P Fits Small E.
destruct (grow_call_arrays _ _ _ _ _ _ Code T Head Low Lim Fit Large E) as ((nodes & order & Ranges & Below & Room & K & N & O) & Count).
pose proof (grow_call_length _ _ _ _ _ _ Code T Head Low Lim Fit Large E) as L.
pose proof (grow_call_header _ _ _ _ _ _ 8 ltac:(auto) Code T Head Low Lim Fit Large E) as Str.
pose proof (proj1(evaluate_invariants _ _ _ _ E)) as Dt.
destruct Head as (_ & _ & _ & Ds & S);change (gas_cell t tab 8=gas_cell s tab 8) in Str.
exists nodes,order;unfold leaf_array_layout,leaf_table_slot;repeat first [assumption|solve [nia]|solve [rewrite Dt;apply Dom;auto]|solve [rewrite Dt;assumption]|solve [congruence]|split].
Qed.
Theorem grown_node_leaf_layout {F} (s t:state 64 F) tab heap idx size stride pos cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> growth_leaf_slots s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order,leaf_array_layout t tab idx size stride heap nodes order pos (2*cap).
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots (Grow & Ix) P Width Size Run.
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
destruct (grow_call_leaf_layout two u tab heap idx size stride pos cap Code T2 H Low Lim Fit Large Slots Ix P Width Size Guard) as (nodes & order & Layout).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact T2).
exists nodes,order;eapply (leaf_layout_transfer u finish);[exact (proj1(evaluate_invariants _ _ _ _ End))| |exact Layout].
intros f Bound;exact (node_finish_keeps u finish tab ret f Bound Tu End).
Qed.






Definition insertion_table_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap:=
array_ranges tab nodes order cap /\ w2n tab+88<=w2n keys /\ w2n keys+(cap+1)*stride<=w2n nodes /\
w2n pos<=cap /\ size<=stride /\ leaf_table_slot s tab 0 (n2w size) /\
leaf_table_slot s tab 8 (n2w stride) /\ leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\ leaf_table_slot s tab 24 pos /\ leaf_table_slot s tab 48 order.
End Qz189.

Module Qz18a.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz166 Qz167 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Fixpoint walk_preserves key (p:prog 64):bool:=
match p with
| panLang.Skip|panLang.Break|panLang.Continue=>true
| Assign Local k _=>negb(bool_decide(k=key))
| Dec k _ _ q=>negb(bool_decide(k=key)) && walk_preserves key q
| Seq l r|If _ l r=>walk_preserves key l && walk_preserves key r
| While _ q=>walk_preserves key q
| _=>false end.
Definition walk_observation {F} key (s:state 64 F):=(state_frame s,FLOOKUP(locals s) key).
Definition walk_exit (r:option(result 64)):=match r with Some(panSem.Return _)=>False|_=>True end.
Definition walk_contract {F} key p:=forall (s t:state 64 F) r,evaluate(p,s)=(r,t) ->
(resumes r -> walk_observation key t=walk_observation key s) /\ walk_exit r.
Lemma walk_while_contract {F} key g b:@walk_contract F key b -> @walk_contract F key (While g b).
Proof.
intros Body s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct (negb _);[|injection E as <- <-;split;[intro;reflexivity|exact I]];destruct (clock s=?0) eqn:Z;[injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [[o|] u] eqn:R;pose proof(evaluate_clock _ _ _ _ R) as Cl;cbn [clock dec_clock set_clock] in Cl;
destruct (Body _ _ _ R) as (Obs & Good);unfold dec_clock in Obs.
1:destruct o;try solve [injection E as <- <-;split;[intro;apply Obs;exact I || contradiction|exact I]];try contradiction.
all:destruct (IH (clock u) ltac:(lia) u eq_refl t r E) as (K & Ok);split;[intro Res;rewrite (K Res);apply Obs;exact I|exact Ok].
Qed.
Lemma walk_preserves_sound {F} key p:walk_preserves key p=true -> @walk_contract F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply walk_while_contract,IHp,C].
all:intros st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
- apply Bool.andb_true_iff in C as [Diff Safe];assert (Ne:m<>key) by (intro Eq;subst m;change (negb(bool_decide(key=key))=true) in Diff;assert (Q:bool_decide(key=key)=true) by (apply bool_decide_spec;reflexivity);rewrite Q in Diff;discriminate).
destruct (eval st e);[destruct (bool_decide _) in E|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
lazymatch type of E with context[evaluate(p,?entry)]=>destruct (evaluate(p,entry)) as [o u] eqn:R in E end;injection E as <- <-;destruct (IHp Safe _ _ _ R) as (H & Ok);split;[intro Res;specialize (H Res)|exact Ok].
change ((state_frame u,FLOOKUP(res_var (locals u)(m,FLOOKUP(locals st)m)) key)=(state_frame st,FLOOKUP(locals st)key)).
change ((state_frame u,FLOOKUP(locals u)key)=(state_frame st,FLOOKUP(locals st |+ (m,v)) key)) in H.
rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE in H;repeat destruct (decide _);congruence.
- destruct v;try discriminate C;cbn [walk_preserves] in C.
destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
injection E as <- <-;split;[intro Res|exact I];unfold walk_observation;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [Eq|Ne];[subst m;assert (Q:bool_decide(key=key)=true) by (apply bool_decide_spec;reflexivity);rewrite Q in C;discriminate|reflexivity].
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[o|] u] eqn:R.
+ injection E as <- <-;exact (IHp1 A _ _ _ R).
+ destruct (IHp1 A _ _ _ R) as [H _];rewrite <-(H I);exact(IHp2 B _ _ _ E).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;split;[intro Ok;contradiction || reflexivity|exact I]].
destruct (negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
Qed.

Lemma insert_walk_no_return {F} (s t:state 64 F) v:evaluate(insert_loop,s)<>(Some(panSem.Return v),t).
Proof. intro E;exact(proj2(walk_preserves_sound (strlit "t") insert_loop eq_refl s t _ E)). Qed.
End Qz18a.

Module Qz18b.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz166 Qz167 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz16c Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Definition new_key_insertion:=first_difference_call(insertion_setup insertion_allocations).
End Qz18b.

Module Qz18c.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz166 Qz167 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz16c Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz157 Qz34 Qz80 Qz12f Qz0 Qz11.
Definition set_comparison:=site [nested;nested;nested;nested;right_seq] (function_body guestFn_htab_set).
Definition update_existing:=match set_comparison with DecCall _ _ _ _ (Seq (If _ p _) _)=>p|_=>panLang.Skip end.
Definition same_key_guard:exp 64:=Cmp NotEqual (Var Local(strlit "eq")) (Const(n2w 0)).
Definition after_set_comparison:=Seq(If same_key_guard update_existing panLang.Skip)new_key_insertion.
Lemma set_comparison_shape:set_comparison=DecCall (strlit "eq") One (strlit "memeq")
[existing_key_address;Var Local(strlit "key");Var Local(strlit "klen")] after_set_comparison.
Proof. reflexivity. Qed.
Lemma update_existing_exits {F} (s t:state 64 F):evaluate(update_existing,s)<>(None,t).
Proof.
intro E;let literal:=eval cbv [update_existing set_comparison site function_body guestFn_htab_set panLang.body] in update_existing in change update_existing with literal in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(?p,s)]=>destruct (evaluate(p,s)) as [[r|] u] in E end;[discriminate E|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;discriminate E.
Qed.
End Qz18c.

Module Qz18d.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz34 Qz80 Qz12f Qz0 Qz11.
Import Qz18c Qz153 Qz16d Qz157 Qz166 Qz16c Qz167 Qz169.
Import Qz16a Qz14e Qzfd Qz156.
Import Qz1c Qzf0 Qzde.
Lemma discard_returned_grade {F} (s t:state 64 F) f args k:
let p:=Call (Some(None,None)) f args in
evaluate(p,s)=(None,t) -> source_work statement_steps p s=Some k ->
exists vs body ls sh rv z j,extra.OPT_MMAP(eval s) args=Some vs /\ lookup_code(code s) f vs=Some(body,(ls,sh)) /\
let entry:=set_locals ls (dec_clock s) in evaluate(body,entry)=(Some(panSem.Return rv),z) /\
source_work statement_steps body entry=Some j /\ t=set_locals(locals s) z /\ k=statement_steps p+j.
Proof.
intros p E W;unfold p in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;try discriminate E.
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L;try discriminate E;destruct (clock s=?0);try discriminate E.
rewrite fix_clock_evaluate in E;set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(body,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);try discriminate E;injection E as <-.
destruct (source_work_total statement_steps body entry) as (j & J);rewrite J in W;injection W as <-.
exists vs,body,ls,sh,v,z,j;repeat split;try reflexivity;try exact B;try exact J;try exact L;unfold p;rewrite N.add_0_r;reflexivity.
Qed.
Definition access_charge_guard:exp 64:=Cmp Equal (Var Local(strlit "c")) (Const(n2w 3000)).
Definition call_warm_address:prog 64:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "addr")].
End Qz18d.

Module Qz18e.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz34 Qz80 Qz12f Qz0 Qz11.
Import Qz18c Qz153 Qz16d Qz157 Qz166 Qz16c Qz167 Qz169.
Import Qz16a Qz14e Qzfd Qz156.
Import Qz1c Qzf0 Qzde.
Import Qz18d Qz9d Qz9e Qz4a Qz149 Qz68.
Lemma charge_gas_frame {F} (s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 184)%w -> memory t a=memory s a.
Proof.
intros Ev E;destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & fin & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_raise_guard _ _ _ _ _ _ _ Run) as (_ & Stores).
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Put & Tail).
destruct (stored_value _ _ _ _ Put) as (val & Diff);destruct (op_returns_word _ _ _ _ Diff) as (v & ->).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) Diff Put) as (_ & _ & Other1).
pose proof (proj2(store_keeps_bindings _ _ _ _ Put)) as G1.
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
destruct (stored_value _ _ _ _ Put2) as (val & Sum);destruct (op_returns_word _ _ _ _ Sum) as (v2 & ->).
assert (Ex:FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)) by (rewrite G1;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 Ex) Sum Put2) as (_ & _ & Other2).
pose proof (proj2(store_keeps_bindings _ _ _ _ Put2)) as G2.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;try discriminate End;injection End as _ <-.
split;[change (globals y=globals entry);congruence|intros a D1 D2;change (memory y a=memory entry a);rewrite Other2,Other1 by assumption;reflexivity].
Qed.





Lemma access_cost_alternatives {F} (s t:state 64 F) v:
evaluate(function_body guestFn_access_gas_cost,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 100) \/ v=ValWord(n2w 3000).
Proof.
intro E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & sh & rv & z & fin & _ & _ & _ & Run & _).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context[eval ?st ?g]=>destruct (eval st g) as [[[w]| | ]|] in Run end;try discriminate Run;destruct (negb _) in Run.
- rewrite (evaluate_eqn (panLang.Return _)) in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;try discriminate Run;injection Run as <- _;auto.
- rewrite (evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;try discriminate Run;injection Run as <- _;auto.
Qed.





Lemma observed_guest_body {F} f params d sh:
FLOOKUP guest_table f=Some(params,(function_body d,sh)) ->
@preserves_frame F (function_body d) -> @observed_call F _ (fun s=>s) f.
Proof.
intros Fn Pure vs b ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact Pure.
Qed.
End Qz18e.

Module Qz18f.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz34 Qz80 Qz12f Qz0 Qz11.
Import Qz18c Qz153 Qz16d Qz157 Qz166 Qz16c Qz167 Qz169.
Import Qz16a Qz14e Qzfd Qz156.
Import Qz1c Qzf0 Qzde.
Import Qz18d Qz9d Qz9e Qz68.
Import Qz18e Qz15e.
Import Qz4a Qz149.














Import GasLimit.
(** The component counts actual work above the returned continuation. Gas
    conserved across child frames can be combined with [access_split]. *)
Inductive access_debits (rate:N):N -> N -> N -> N -> Prop :=
| access_end available:access_debits rate available available 0 0
| access_paid available before after remaining work rest cold cost:
before<=available -> (cost=100 \/ cost=3000) -> after+cost=before ->
work<=rate*cost -> access_debits rate after remaining rest cold ->
access_debits rate available remaining (work+rest) ((if cost=?3000 then 1 else 0)+cold)
| access_burn available remaining:remaining<=available -> access_debits rate available remaining 0 0
| access_split a b x y m n p q:
access_debits rate a x m p -> access_debits rate b y n q ->
access_debits rate (a+b) (x+y) (m+n) (p+q).
End Qz18f.

Module Qz190.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz180 Qz32 Qz151 Qz150.
Import Qz182 Qz183 Qz181 Qz189 Qz16b Qz159 Qz184 Qz67 Qz50 Qz42 Qz54.
Import Qz18a Qz187 Qz4f Qz8c Qz14a Qz152 Qzd4.
Import Qz18b Qz15c Qz14b Qz34 Qz80 Qz12f Qz0 Qz11.
Import Qz18c Qz153 Qz16d Qz157 Qz166 Qz16c Qz167 Qz169.
Import Qz16a Qz14e Qzfd Qz156.
Import Qz1c Qzf0 Qzde.
Import Qz18d Qz9d Qz9e Qz68.
Import Qz18e Qz15e.
Import Qz4a Qz149.
Import Qz18f Qz16.
Import Parameters SourceSemantics.
Lemma stack_pop_frame {F} (s t:state 64 F) ev sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")16)=Some(ValWord sp) ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ gas_cell t ev 16=panSem.Word(sp-n2w 1)%w /\
forall x,x<>(ev+n2w 16)%w -> memory t x=memory s x.
Proof.
intros Ev Stack E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & fin & Read & Body & ->).
change (eval s (gas_load(strlit "ev")16)=Some v) in Read;rewrite Stack in Read;injection Read as <-.
set (entry:=set_var(strlit "sp")(ValWord sp) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Run).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Sp:has_word entry (strlit "sp") sp) by apply bind_same.
assert (Sub:eval entry (Op Sub [Var Local(strlit "sp");Const(n2w 1)])=Some(ValWord(sp-n2w 1)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Sp;reflexivity).
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body] in Run;rewrite Sub in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & End).
pose proof(store_keeps_bindings _ _ _ _ Write) as (_ & Gl).
lazymatch type of Write with evaluate(_,?st)=_=>set (mid:=st) in * end.
assert (Nsp:eval mid (Var Local(strlit "sp"))=Some(ValWord(sp-n2w 1)%w)) by apply bind_same.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval mid _ ev 16 Ev) Nsp Write) as (_ & Slot & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End.
destruct (eval u _) as [r|];try discriminate End;destruct (_<=?_);try discriminate End;injection End as <- <-.
split;[exact Gl|split;[exact Slot|exact Other]].
Qed.

Import Qz185.
End Qz190.

Module Qz191.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz185 Qz18f Qz19 Qz18 Qz80 Qz3 Qzc Qz10 Qz8c Qzd4 Qz184.
Open Scope N_scope.
Local Opaque evaluate.
Definition balance_tail:=site [nested;nested;nested;right_seq;right_seq] (function_body guestFn_op_balance).
End Qz191.

Module Qz192.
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

Import Qz32 Qz14f.
Definition pair_load_result {F} cursor parent old (s:state 64 F) r t :=
clock t=clock s /\ (repeats_loop r=true -> exists addr,memaddrs s addr /\
t=assign_pair cursor parent (ValWord old) (panSem.Val(memory s addr)) s).
Lemma remember_loaded_choice {F} cursor parent g l h (s : state 64 F) r t old : has_word s cursor old ->
evaluate (Seq (Assign Local parent (Var Local cursor)) (If g (Assign Local cursor (panLang.Load One l)) (Assign Local cursor (panLang.Load One h))),s)=(r,t) ->
pair_load_result cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _)); cbn [evaluate_body eval]; rewrite W.
destruct (is_valid_value _ _ _ _); [|intro E; injection E as <- <-; split; [reflexivity|discriminate]].
intro E. exact (loaded_choice _ _ _ _ _ _ _ E).
Qed.

Lemma insert_loaded_effect {F} (s : state 64 F) r t old : has_word s (strlit "n") old ->
evaluate (insert_body,s)=(r,t) -> pair_load_result (strlit "n") (strlit "p") old s r t.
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
apply (remember_loaded_choice _ _ _ _ _ _ _ _ old I) in S. destruct S as [C U]; split; [exact C|].
intro repeat; destruct (U repeat) as (addr & D & ->). exists addr;split;[exact D|apply restore_after_two;discriminate].
Qed.

Lemma insert_loaded_advance {F} (s:state 64 F) r t : evaluate(insert_loop,s)=(r,t) ->
clock s<=1+clock t \/ exists old addr,has_word s (strlit "n") old /\ memaddrs s addr /\ 0<clock s /\
evaluate(insert_loop,assign_pair (strlit "n") (strlit "p") (ValWord old) (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
rewrite insert_shape;intro Run.
destruct (FLOOKUP (locals s) (strlit "n")) as [[[old]|fs|nm fs]|] eqn:W.
2-4: rewrite bad_cursor in Run;[injection Run as <- <-;left;lia|intros w H;unfold ValWord in H;congruence].
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s (cursor_guard (strlit "n"))) as [[[v]|fs|nm fs]|] eqn:G;try (injection Run as <- <-;left;lia).
destruct (negb _) in Run;[|injection Run as <- <-;left;lia].
destruct (clock s=?0) eqn:C in Run;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct (evaluate(insert_body,dec_clock s)) as [o u] eqn:B in Run.
destruct (insert_loaded_effect (dec_clock s) o u old W B) as (Cl & Next);cbn [clock dec_clock set_clock] in Cl.
destruct (repeats_loop o) eqn:A.
- destruct (Next eq_refl) as (addr & Dom & ->);right;exists old,addr;split;[exact W|split;[exact Dom|split;[lia|]]].
destruct o as [exit|];[destruct exit|];try discriminate A;exact Run.
- destruct o as [exit|];[destruct exit|];try discriminate A;injection Run as <- <-;left;lia.
Qed.
Definition origin_count:=1+mapped_cells.
Definition origin_value {F} (s:state 64 F) i :=
if i=?0 then match FLOOKUP (locals s) (strlit "n") with Some v=>v|None=>ValWord(n2w 0) end
else panSem.Val(memory s (mapped_cell (i-1))).
Definition insert_frame {F} (s:state 64 F) i:=if i=?0 then s else
assign_pair (strlit "n") (strlit "p") (origin_value s (i/origin_count)) (origin_value s (i mod origin_count)) s.
Lemma insert_frame_current {F} (s:state 64 F) i old :
has_word (insert_frame s i) (strlit "n") old -> origin_value s (i mod origin_count)=ValWord old.
Proof.
unfold insert_frame;destruct (N.eqb_spec i 0) as [->|NZ].
- intro W;change (match FLOOKUP (locals s) (strlit "n") with Some v=>v|None=>ValWord(n2w 0) end=ValWord old);rewrite W;reflexivity.
- unfold assign_pair,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;intros [= Eq];exact Eq.
Qed.
Definition origin_pair p n:=n+p*origin_count.
Lemma insert_frame_pair {F} (s:state 64 F) p j : j<mapped_cells ->
insert_frame s (origin_pair p (1+j))=
assign_pair (strlit "n") (strlit "p") (origin_value s p) (panSem.Val(memory s (mapped_cell j))) s.
Proof.
intro Small;unfold insert_frame,origin_pair;assert (NZ:origin_count<>0) by discriminate.
replace (1+j+p*origin_count=?0) with false by (symmetry;apply N.eqb_neq;lia).
rewrite N.div_add,N.Div0.mod_add by exact NZ;rewrite N.div_small,N.mod_small by (unfold origin_count;lia).
rewrite N.add_0_l;unfold origin_value at 2;replace (1+j=?0) with false by (symmetry;apply N.eqb_neq;lia).
replace (1+j-1) with j by lia;reflexivity.
Qed.
Definition insert_cell_ticks:=1+origin_count*origin_count.
Theorem insert_cell_loop {F}:@terminating_budget F insert_loop insert_cell_ticks.
Proof.
intros s r t M Run Good.
assert (adv:forall i k o u,i<origin_count*origin_count -> evaluate(insert_loop,set_clock k (insert_frame s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<origin_count*origin_count /\ 0<k /\ evaluate(insert_loop,set_clock (k-1) (insert_frame s j))=(o,u)).
{ intros i k o u _ E _;destruct (insert_loaded_advance _ _ _ E) as [Stop|(old & addr & Old & Dom & Pos & Next)];[left;exact Stop|].
pose proof (insert_frame_current s i old Old) as Decode.
assert (D:ordinaryDomain addr).
{ change (memaddrs (insert_frame s i) addr) in Dom;unfold insert_frame in Dom;destruct (i=?0);change (memaddrs s addr) in Dom;rewrite (proj2 M) in Dom;exact Dom. }
destruct (mapped_index _ D) as (j & Fit & ->).
right;exists (origin_pair (i mod origin_count) (1+j));split.
- pose proof (N.mod_lt i origin_count ltac:(discriminate)).
assert (1+j<origin_count) by (unfold origin_count;lia);unfold origin_pair;nia.
- split;[exact Pos|];rewrite insert_frame_pair by exact Fit;rewrite Decode.
unfold insert_frame in Next;destruct (i=?0);[exact Next|].
rewrite pair_shadow in Next;exact Next. }
eapply (indexed_walk_cost insert_loop (insert_frame s) (origin_count*origin_count) adv (clock s) 0);
[unfold origin_count,mapped_cells;lia| |exact Good].
change (evaluate(insert_loop,set_clock (clock s) s)=(r,t));replace (set_clock (clock s) s) with s by (destruct s;reflexivity);exact Run.
Qed.

Import Qzc7 Qz80 Qz7f Qz10 Qz14a.
Definition insert_cell_extra (_:exp 64) (_:prog 64):=Some (46*insert_cell_ticks).
Lemma insert_cell_checked {F}:@loop_obligations insert_cell_extra F (function_body guestFn_htab_set).
Proof.
cbn [function_body guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change (@fine_budget F statement_steps insert_loop (4+46*insert_cell_ticks)).
intros s r t k M E good W.
destruct (loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42 (proj2 insert_prices) s) as (j & Loop & Bound).
pose proof (source_work_loop _ _ _ _ _ Loop) as Work.
change (source_work statement_steps insert_loop s=Some j) in Work;rewrite W in Work;injection Work as <-.
rewrite <- insert_shape in Bound;rewrite (proj1 insert_prices),E in Bound;cbn [snd] in Bound;pose proof (insert_cell_loop s r t M E good);lia.
Qed.
End Qz192.

Module Qz193.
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
Import Qz3 Qz5 Qz1 Qz18 Qzb8 Qzcb Qz80 Qzc.
Open Scope N_scope.
Definition scan_calibration d:=let callee:=fun _:mlstring=>@None N in
let p:=function_body d in let rate:=local_rate callee p in
if rate_checks rate callee p then option_map (fun base=>(base,rate)) (shallow_quote callee p) else None.
Definition scan_steps base rate size:=base+rate*(size/8+size mod 8).
Theorem scan_steps_sound {F} d base rate (s:state 64 F) size :
checked_scan d -> scan_calibration d=Some(base,rate) -> mapped s ->
size+32<dimword 64 -> has_word s (strlit "n") (n2w size) ->
Qzcb.work_at s (function_body d) (scan_steps base rate size).
Proof.
intros Shape Cal M Fit N r t k E Nt W;unfold scan_calibration in Cal.
destruct (rate_checks _ _ _) eqn:C in Cal;try discriminate Cal;destruct (shallow_quote _ _) as [b|] eqn:B in Cal;try discriminate Cal;injection Cal as <- <-.
assert (Env:@normal_env F (fun _=>None)) by (intros f args p sh n _ Bad;discriminate Bad).
pose proof (shallow_quote_sound _ _ Env _ _ C B s r t k M E Nt W) as Work.
pose proof (guest_scan_cost d s size Shape Fit N) as Count;rewrite E,scan_cost_exact in Count;cbn [snd] in Count.
unfold scan_steps;eapply N.le_trans;[exact Work|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
Example checked_scan_calibrations :
(scan_calibration guestFn_memzero,scan_calibration guestFn_memcpy)=(Some(36,65),Some(38,96)).
Proof. vm_compute;reflexivity. Qed.
Import Qz147.
Lemma clear_call_steps {F} (s:state 64 F) dst len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call (Some(None,None)) (strlit "memzero") [dst;len] in
Qzcb.work_at s p (statement_steps p+scan_steps 36 65 size).
Proof.
intros M Len Fit p;apply discard_call_work;intros vs b ls sh Args L.
cbn [extra.OPT_MMAP] in Args;rewrite Len in Args;destruct (eval s dst) in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj1 scan_code_lookup) in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply (scan_steps_sound guestFn_memzero 36 65);[exact (proj2 actual_scans)|exact (f_equal fst checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
Lemma copy_call_steps {F} (s:state 64 F) dst src len size :
mapped s -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
let p:=panLang.Call (Some(None,None)) (strlit "memcpy") [dst;src;len] in
Qzcb.work_at s p (statement_steps p+scan_steps 38 96 size).
Proof.
intros M Len Fit p;apply discard_call_work;intros vs b ls sh Args L.
cbn [extra.OPT_MMAP] in Args;rewrite Len in Args;destruct (eval s dst),(eval s src) in Args;try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj2 scan_code_lookup) in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply (scan_steps_sound guestFn_memcpy 38 96);[exact (proj1 actual_scans)|exact (f_equal snd checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
End Qz193.

Module Qz194.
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
Import Qz3 Qz5 Qz193 Qz18 Qz7f Qzc Qzb Qz11 Qz80 Qzcd Qzb5 Qzcb Qz10.
Open Scope N_scope.
Definition literal_scan_site (p:prog 64):option N:=
let price b r (w:word 64):= if w2n w+32 <? dimword 64 then Some(statement_steps p+scan_steps b r (w2n w)) else None in
match p with
|panLang.Call (Some(None,None)) f [dst;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memzero") then price 36 65 n else None|_=>None end
|panLang.Call (Some(None,None)) f [dst;src;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memcpy") then price 38 96 n else None|_=>None end
|_=>None end.
Lemma literal_scan_site_sound {F} p n:literal_scan_site p=Some n -> @fine_budget F statement_steps p n.
Proof.
destruct p;try discriminate;destruct o as [[dst handler]|];try discriminate;destruct dst;try discriminate;destruct handler;try discriminate.
destruct l as [|a [|b [|c [|d rest]]]];try discriminate.
- destruct b;try discriminate;cbn [literal_scan_site];destruct (bool_decide (m=strlit "memzero")) eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct (N.ltb_spec (w2n w+32) (dimword 64));try discriminate;intros [= <-] s r t k M;apply (clear_call_steps s a (panLang.Const w) (w2n w) M);[cbn [eval];rewrite n2w_w2n;reflexivity|assumption].
- destruct c;try discriminate;cbn [literal_scan_site];destruct (bool_decide (m=strlit "memcpy")) eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct (N.ltb_spec (w2n w+32) (dimword 64));try discriminate;intros [= <-] s r t k M;apply (copy_call_steps s a b (panLang.Const w) (w2n w) M);[cbn [eval];rewrite n2w_w2n;reflexivity|assumption].
Qed.
Fixpoint scan_site_quote (callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (scan_site_quote callee a) (scan_site_quote callee b))
|If g a b=>prefix_grade (statement_steps p) (both_cost N.max (scan_site_quote callee a) (scan_site_quote callee b))
|Dec _ _ e q=>prefix_grade (1+operand_steps e) (scan_site_quote callee q)
|DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (callee f) (scan_site_quote callee q))
|_=>match literal_scan_site p with Some n=>Some n|None=>normal_quote callee p end end.
Theorem scan_site_quote_sound {F} callee : @normal_env F callee -> forall p n,scan_site_quote callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn [scan_site_quote] in Q.
all:try solve [first [eapply (normal_quote_sound _ Env);exact Q|
lazymatch type of Q with context [match literal_scan_site ?p with _=>_ end] =>
destruct (literal_scan_site p) eqn:Lit;[injection Q as <-;apply literal_scan_site_sound,Lit|eapply (normal_quote_sound _ Env);exact Q] end]].
- destruct (scan_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact (IH _ _ B (set_var m v st) o u h M).
- destruct (scan_site_quote callee p1) as [a|] eqn:A,(scan_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (sequence_work_at _ _ a b st M (fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct (scan_site_quote callee p1) as [a|] eqn:A,(scan_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct (source_work_total statement_steps q st) as [h H];rewrite H in W end;
first [pose proof (IH _ _ A st r t h M E Nt H)|pose proof (IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(scan_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (declaration_call_work_at _ _ _ _ _ a b st (fun _=>True) M).
+ intros ps body ret ls L;split;[intros o u h;exact (Env _ _ _ _ _ L A (set_locals ls (dec_clock st)) o u h M)|auto].
+ intros u ls Mu _ o z h;exact (IH _ _ B (set_locals ls u) o z h Mu).
Qed.
End Qz194.

Module Qz195.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Definition lookup_effects := fold_left add_arena_routine
(List.map strlit ["memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail"]) (fun _=>false).
Lemma lookup_effects_sound {F} : @arena_env F lookup_effects.
Proof. apply fold_arena_env;intros f H;discriminate H. Qed.
Definition ordered_price {F} p n := forall s:state 64 F,mapped s -> guest_arenas s -> work_at s p n.
Definition ordered_callee {F} name n := forall args p sh,
FLOOKUP guest_table name=Some(args,(p,sh)) -> @ordered_price F p n.
Lemma budget_ordered {F} p n : @fine_budget F statement_steps p n -> @ordered_price F p n.
Proof. intros paid s M A r t k;exact (paid s r t k M). Qed.
Lemma ordered_seq {F} p q a b : @ordered_price F p a -> @arena_effect F p ->
@ordered_price F q b -> @ordered_price F (Seq p q) (1+(a+b)).
Proof.
intros left keep right s M A r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left s M A _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left s M A _ _ _ L ltac:(discriminate) J).
pose proof (right u (mapped_preserved _ _ _ _ L M) (keep s u None M A L I) _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Lemma ordered_decl {F} f key sh args q a b : @ordered_callee F f a ->
(forall params body ret,FLOOKUP guest_table f=Some(params,(body,ret)) -> @arena_effect F body) ->
@ordered_price F q b -> @ordered_price F (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros paid keep tail s M A;apply (declaration_call_work_at _ _ _ _ _ a b s (@guest_arenas F));[exact M| |].
- intros ps p ret ls L;split;[exact (paid _ _ _ L (set_locals ls (dec_clock s)) M A)|].
intros v u R;exact (keep _ _ _ L (set_locals ls (dec_clock s)) u _ M A R I).
- intros u ls Mu Au;exact (tail (set_locals ls u) Mu Au).
Qed.
Lemma ordered_decl_final {F} f key sh args q a b : @ordered_callee F f a ->
@fine_budget F statement_steps q b -> @ordered_price F (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros paid tail s M A;apply (declaration_call_work_at _ _ _ _ _ a b s (fun _=>True));[exact M| |].
- intros ps p ret ls L;split;[exact (paid _ _ _ L (set_locals ls (dec_clock s)) M A)|auto].
- intros u ls Mu _ r t k;exact (tail (set_locals ls u) r t k Mu).
Qed.

Lemma node_callable {F} : @ordered_callee F (strlit "_decode_witness_node") node_work.
Proof.
intros ps p sh L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;intros s M A;exact (ordered_node_work s M A).
Qed.

Local Opaque guest_table.
Definition call_keeps allow f := match FLOOKUP guest_table f return bool with
| Some(_,(p,_))=>arena_check allow p | None=>false end.
Lemma call_keeps_sound {F} allow : @arena_env F allow -> forall f,call_keeps allow f=true ->
forall ps p sh,FLOOKUP guest_table f=Some(ps,(p,sh)) -> @arena_effect F p.
Proof. intros env f K ps p sh L;unfold call_keeps in K;rewrite L in K;exact (arena_check_sound _ env p K). Qed.

Inductive order_plan := Plain | Sequence (l r:order_plan) | Bind (tail:order_plan) | LastBind.
Section Checker.
Variable ordinary conditional : mlstring->option N.
Variable allow : mlstring->bool.
Fixpoint ordered_quote (plan:order_plan) (p:prog 64) : option N :=
match plan,p with
| Plain,_=>normal_quote ordinary p
| Sequence l r,Seq x y=>if arena_check allow x then prefix_grade 1 (sum_grades (ordered_quote l x) (ordered_quote r y)) else None
| Bind rest,DecCall _ _ f _ q=>if call_keeps allow f then prefix_grade (statement_steps p) (sum_grades (conditional f) (ordered_quote rest q)) else None
| LastBind,DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (conditional f) (normal_quote ordinary q))
| _,_=>None end.
Local Opaque call_keeps arena_check normal_quote.
Lemma ordered_quote_sound {F} :
@normal_env F ordinary -> (forall f n,conditional f=Some n -> @ordered_callee F f n) ->
@arena_env F allow -> forall plan p n,ordered_quote plan p=Some n -> @ordered_price F p n.
Proof.
intros env calls effects plan;induction plan as [|l IHl r IHr|tail IH|];intros p n Q.
- exact (budget_ordered _ _ (normal_quote_sound _ env p n Q)).
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (arena_check allow p1) eqn:K;[|discriminate Q].
destruct (ordered_quote l p1) eqn:L,(ordered_quote r p2) eqn:R;try discriminate Q.
injection Q as <-;apply ordered_seq;[apply IHl,L|exact (arena_check_sound _ effects _ K)|apply IHr,R].
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (call_keeps allow m0) eqn:K;[|discriminate Q].
destruct (conditional m0) eqn:C,(ordered_quote tail p) eqn:T;try discriminate Q.
injection Q as <-;apply ordered_decl;[apply calls,C|exact (call_keeps_sound _ effects _ K)|apply IH,T].
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (conditional m0) eqn:C,(normal_quote ordinary p) eqn:T;try discriminate Q.
injection Q as <-;apply ordered_decl_final;[apply calls,C|exact (normal_quote_sound _ env _ _ T)].
Qed.
End Checker.
Local Opaque node_work.
Definition with_node ordinary f := if decide (f=strlit "_decode_witness_node") then Some node_work else ordinary f.
Lemma with_node_sound {F} ordinary : @normal_env F ordinary -> forall f n,with_node ordinary f=Some n -> @ordered_callee F f n.
Proof.
intros env f n;unfold with_node;destruct (decide _) as [->|diff].
- intros eq.
pose proof (f_equal (fun x:option N=>match x with Some v=>v|None=>0 end) eq) as same.
change (node_work=n) in same.
subst n.
exact (@node_callable F).
- intros cost ps p sh L;apply budget_ordered;exact (env _ _ _ _ _ L cost).
Qed.
Definition public_decoder_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (with_node ordinary) lookup_effects
(Bind (Sequence Plain (Bind (Sequence Plain LastBind)))) (function_body guestFn_decode_witness_to_mpt).
Definition public_decoder_work := match public_decoder_quote with Some n=>n|None=>0 end.
Example public_decoder_priced : public_decoder_quote=Some public_decoder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque affine_prices public_decoder_work.
Theorem ordered_public_decoder {F} : @ordered_price F (function_body guestFn_decode_witness_to_mpt) public_decoder_work.
Proof.
exact (ordered_quote_sound _ _ _ (affine_prices_sound 2) (with_node_sound _ (affine_prices_sound 2)) lookup_effects_sound
(Bind (Sequence Plain (Bind (Sequence Plain LastBind)))) _ _ public_decoder_priced).
Qed.
End Qz195.

Module Qz196.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.


Definition put_ordered (ordinary:mlstring->option N) f n name := if decide (name=f) then Some n else ordinary name.




Definition storage_body := function_body guestFn_ws_storage_trie.
Definition storage_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (put_ordered ordinary (strlit "decode_witness_to_mpt") public_decoder_work) lookup_effects
(Bind (Sequence Plain LastBind)) (drop_declarations storage_body).
Definition storage_inner_work := match storage_quote with Some n=>n|None=>0 end.


Definition storage_trie_work := declaration_work storage_body storage_inner_work.
Local Opaque affine_prices public_decoder_work storage_inner_work.
End Qz196.

Module Qz197.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63.
Open Scope N_scope.

Definition valid_heap_mark (w:word 64) :=
sourceBase <= w2n w /\ w2n w <= scratchStart /\ aligned 3 w.

Lemma heap_mark_entry : FLOOKUP guest_table (strlit "heap_mark") =
Some ([],(function_body guestFn_heap_mark,One)).
Proof. vm_compute; reflexivity. Qed.
Lemma heap_release_entry : FLOOKUP guest_table (strlit "heap_release") =
Some ([(strlit "m",One)],(function_body guestFn_heap_release,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table evaluate.

Lemma mark_arenas {F} pc ls sh (s t:state 64 F) value :
lookup_code guest_table (strlit "heap_mark") []=Some(pc,(ls,sh)) ->
guest_arenas s -> evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
guest_arenas t /\ exists w,value=ValWord w /\ valid_heap_mark w.
Proof.
intros L (hp & fp & sp & P & O) E;unfold lookup_code in L;rewrite heap_mark_entry in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold function_body in E;cbn [guestFn_heap_mark body] in E;rewrite evaluate_eqn in E;
cbn [evaluate_body eval lookup_kvar set_locals globals] in E;rewrite (proj1 P) in E;
destruct (_<=?_);[injection E as <- <-|discriminate].
split;[exists hp,fp,sp;auto|exists hp;split;[reflexivity|]].
unfold valid_heap_mark,ordered_arenas in *;tauto.
Qed.

Lemma release_arenas {F} pc ls sh (s t:state 64 F) w value :
lookup_code guest_table (strlit "heap_release") [ValWord w]=Some(pc,(ls,sh)) ->
valid_heap_mark w -> guest_arenas s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> guest_arenas t.
Proof.
intros L W (hp & fp & sp & P & O) E;unfold lookup_code in L;rewrite heap_release_entry in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold function_body in E;cbn [guestFn_heap_release body] in E;rewrite evaluate_eqn in E;
cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval lookup_kvar] in E.
match type of E with context [match ?x with None=>_ | Some _=>_ end] =>
assert (Arg:x=Some(ValWord w)) by
(change (FLOOKUP (FEMPTY |+ (strlit "m",ValWord w)) (strlit "m")=Some(ValWord w));
rewrite FLOOKUP_UPDATE;reflexivity);rewrite Arg in E end.
destruct (is_valid_value _ _ _ _);[|discriminate].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_);[injection E as _ <-|discriminate].
exists w,fp,sp;split.
- unfold arena_pointers;cbn [empty_locals set_locals set_kvar set_global set_globals globals];
rewrite !FLOOKUP_UPDATE;repeat split;apply P || reflexivity.
- unfold valid_heap_mark,ordered_arenas in *;tauto.
Qed.
End Qz197.

Module Qz198.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz197 Qz5 Qz18 Qz63 Qz1 Qz76 Qz42 Qz75.
Local Opaque guest_table evaluate.
Open Scope N_scope.

Definition saved_marks {F} (keys:list mlstring) (s:state 64 F) :=
forall key,In key keys -> exists w,has_word s key w /\ valid_heap_mark w.
Definition marked_effect {F} keys p := forall (s t:state 64 F) r,
mapped s -> guest_arenas s -> saved_marks keys s ->
evaluate(p,s)=(r,t) -> successful r -> guest_arenas t.

Lemma release_saved_mark {F} keys key : In key keys ->
@marked_effect F keys (panLang.Call (Some(None,None)) (strlit "heap_release") [Var Local key]).
Proof.
intros member s t r M A Saved E Ok;destruct (Saved key member) as (w & W & Valid).
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite W in E;cbn [option.OPTION_BIND] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
pose proof (release_arenas _ _ _ (dec_clock s) _ _ _ L Valid A B) as Post.
destruct (negb _);injection E as <- <-;exact Post.
Qed.

Lemma add_saved_mark {F} keys key w (s u:state 64 F) : saved_marks keys s -> valid_heap_mark w ->
saved_marks (key::keys) (set_var key (ValWord w) (set_locals (locals s) u)).
Proof.
intros Saved V name Member;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide _) as [Eq|Neq];[exists w;auto|];destruct Member as [Eq|I];[congruence|exact (Saved name I)].
Qed.

Lemma bind_heap_mark {F} keys key shape tail :
@marked_effect F (key::keys) tail ->
@marked_effect F keys (DecCall key shape (strlit "heap_mark") [] tail).
Proof.
intros P s t r M A Saved E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction].
destruct (evaluate(tail,_)) as [ret z] eqn:T;injection E as <- <-.
destruct (mark_arenas _ _ _ (dec_clock s) _ _ L A B) as (Au & w & -> & V).
match type of T with evaluate(_,?start)=_ => exact (P start _ _ (mapped_preserved _ _ _ _ B M) Au (add_saved_mark _ _ _ s u Saved V) T Ok) end.
Qed.
End Qz198.

Module Qz199.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz198 Qz197 Qz5 Qz18 Qz63 Qz1 Qz76 Qz42 Qz75.
Local Opaque guest_table evaluate.
Open Scope N_scope.

Definition unshadowed key keys := filter (fun k:mlstring=>bool_decide (k<>key)) keys.
Lemma save_others {F} keys key value (s u:state 64 F) :
saved_marks keys s -> saved_marks (unshadowed key keys) (set_var key value (set_locals (locals s) u)).
Proof.
intros S k H;apply filter_In in H as [I D];apply bool_decide_spec in D;destruct (S k I) as (w & At & V);
exists w;split;[|exact V];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence.
Qed.

Fixpoint checkpoint_slot key (p:prog 64) :=
match p with
| StoreByte _ _|Store32 _ _=>true
| Seq a b=>checkpoint_slot key a && checkpoint_slot key b
| Dec _ _ _ b | While _ b=>checkpoint_slot key b
| _=>Qz42.framed key p end.

Lemma checkpoint_slot_sound {F} key p : checkpoint_slot key p=true -> @keeps_slot F key p.
Proof.
induction p;cbn [checkpoint_slot];try apply framed_sound;try (intro C;apply while_keeps_slot,IHp,C).
all: intros C st t r E R;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B R)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?v with _=>_ end]=>destruct v end].
- repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?v with _=>_ end]=>destruct v end].
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as [Ca Cb];destruct (evaluate(p1,st)) as [[res|] u] eqn:B.
+ injection E as <- <-;exact (IHp1 Ca st _ _ B R).
+ rewrite (IHp2 Cb u _ _ E R);exact (IHp1 Ca st _ _ B I).
Qed.

Definition surviving_marks keys p := filter (fun k=>checkpoint_slot k p) keys.
Lemma saved_after {F} keys p (s u:state 64 F) :
saved_marks keys s -> evaluate(p,s)=(None,u) -> saved_marks (surviving_marks keys p) u.
Proof.
intros S E k H;apply filter_In in H as [I K];destruct (S k I) as (w & At & V);
exists w;split;[unfold has_word;rewrite (checkpoint_slot_sound k p K s u None E Logic.I);exact At|exact V].
Qed.

Definition release_check keys (p:prog 64) :=
match p with panLang.Call (Some(None,None)) f [Var Local key] =>
bool_decide (f=strlit "heap_release") && existsb (fun k=>bool_decide(k=key)) keys
| _=>false end.
Lemma release_check_sound {F} keys p : release_check keys p=true -> @marked_effect F keys p.
Proof.
destruct p;try discriminate;destruct o as [[[[kind slot]|][handler|]]|];try discriminate;
destruct l as [|e [|e2 rest]];try discriminate;destruct e;try discriminate;destruct v;try discriminate;
cbn [release_check];intros C;apply Bool.andb_true_iff in C as [Name Member];
apply bool_decide_spec in Name;subst;apply release_saved_mark;apply existsb_exists in Member as [k [I Eq]];
apply bool_decide_spec in Eq;subst;exact I.
Qed.

Definition mark_invocation (f:mlstring) (args:list (exp 64)) :=
match args with []=>bool_decide(f=strlit "heap_mark") | _=>false end.
Lemma mark_invocation_valid f args : mark_invocation f args=true -> f=strlit "heap_mark" /\ args=[].
Proof. destruct args;[cbn [mark_invocation];intros C;apply bool_decide_spec in C;auto|discriminate]. Qed.

Fixpoint marked_check allow keys (p:prog 64) :=
match p with
| Seq a b=>marked_check allow keys a && marked_check allow (surviving_marks keys a) b
| If _ a b=>marked_check allow keys a && marked_check allow keys b
| Dec key _ _ tail=>marked_check allow (unshadowed key keys) tail
| DecCall key _ f args tail=>
if mark_invocation f args then marked_check allow (key::keys) tail
else allow f && marked_check allow (unshadowed key keys) tail
| _=>arena_check allow p || release_check keys p end.

Lemma marked_check_sound {F} allow : @arena_env F allow -> forall p keys,
marked_check allow keys p=true -> @marked_effect F keys p.
Proof.
intros Env p;induction p;intros keys;cbn [marked_check];
try solve [intros C;apply Bool.orb_true_iff in C as [C|C];
[intros st0 t r M A _;apply (arena_check_sound allow Env _ C st0 t r M A)|apply release_check_sound,C]].
- intros C st0 t r M A S E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct (eval st0 e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
match type of B with evaluate(_,?st)=_=>exact (IHp _ C st _ _ M A (save_others _ _ _ st0 st0 S) B Ok) end.
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Ca Cb];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p1,st0)) as [[res|] u] eqn:B;[injection E as <- <-;exact (IHp1 _ Ca _ _ _ M A S B Ok)|].
exact (IHp2 _ Cb _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 _ Ca _ _ _ M A S B I) (saved_after _ _ _ _ S B) E Ok).
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st0 e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 _ Ca _ _ _ M A S E Ok)|exact (IHp2 _ Cb _ _ _ M A S E Ok)].
- destruct (mark_invocation _ _) eqn:IsMark;[apply mark_invocation_valid in IsMark as [-> ->];intros C;apply bind_heap_mark,IHp,C|].
intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Call Tail];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E.
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st0=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?st)=_=>exact (IHp _ Tail st _ _ (mapped_preserved _ _ _ _ B M)
(Env _ Call _ _ _ _ L (dec_clock st0) _ _ M A B) (save_others _ _ _ st0 u S) T Ok) end.
Qed.

Definition add_marked_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if marked_check allow [] p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_marked_env {F} allow f : @arena_env F allow -> @arena_env F (add_marked_routine allow f).
Proof.
intros Env;unfold add_marked_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:D;[|exact Env].
destruct (marked_check allow [] body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>exact (marked_check_sound allow Env body [] Check st t _ M A (fun k I=>False_rect _ I) E I) end.
Qed.
Definition fold_marked_env {F} := fold_property add_marked_routine (@arena_env F) (@extend_marked_env F).
End Qz199.

Module Qz19a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz49 Qz3 Qz76 Qz4f Qz9f Qz63 Qz67 Qz5 Qz18 Qz90.
Open Scope N_scope.

Lemma alloc_arena_call {F} : @arena_call_effect F (strlit "alloc").
Proof.
intros vs p ls sh L s t v M (hp & fp & sp & Ptr & Ord) E.
pose proof L as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct (_ && _)%bool eqn:B;[|discriminate K].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as [[size]| | ];try discriminate A.
destruct (alloc_array_call size _ _ _ s t hp fp sp v (proj1 M) Ptr Ord L E) as (_ & _ & P & O & _);exists (heap_next hp size),fp,sp;split;assumption.
Qed.
Lemma arena_frame_call {F} f : @frame_call F f -> @arena_call_effect F f.
Proof.
intros Fr vs p ls sh L s t v M (hp & fp & sp & P & O) E.
assert (Start:framed s (set_locals ls s) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
destruct (Fr _ _ _ _ L s _ _ _ _ _ _ Start E) as (_ & Ot & Pt & _);exists hp,fp,sp;auto.
Qed.
Definition arena_primitives (f:mlstring) :=
bool_decide (f=strlit "alloc" \/ f=strlit "rlp_item" \/ f=strlit "rlp_validate_items" \/ f=strlit "trap_with").
Lemma primitive_arena_env {F} : @arena_env F arena_primitives.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as [->|[->|[->| ->]]].
- apply alloc_arena_call.
- apply arena_frame_call,item_framed.
- apply arena_frame_call,validator_framed_call.
- intros args pc ls rt L s t v M A E;unfold lookup_code in L;rewrite trap_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
exfalso;exact (trap_excludes_return _ _ _ E).
Qed.
Definition setup_arena_env := fold_left add_arena_routine
(map strlit ["hdr_bytes_field";"hdr_raw_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"rlp_fail";"rlp_decode_fully";"rlp_read_length";"rlp_item_total_unchecked";"rlp_item_header";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"decode_header";"keccak_f1600";"keccak_absorb_block";"memcpy";"memzero";"keccak256";"memeq";"validate_headers";"htab_new";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"nodedb_build";"trap_with";"udivmod";"udiv";"check_gas_limit"]) arena_primitives.
Lemma setup_arena_checked {F} : @arena_env F setup_arena_env.
Proof. exact (@fold_arena_env F _ _ (@primitive_arena_env F)). Qed.
Lemma headers_preserve_arenas {F} : @arena_call_effect F (strlit "validate_headers").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
Lemma database_preserves_arenas {F} : @arena_call_effect F (strlit "nodedb_build").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
Lemma gas_limit_preserves_arenas {F} : @arena_call_effect F (strlit "check_gas_limit").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
End Qz19a.

Module Qz19b.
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
Import Qz9a Qz76 Qz199 Qz19a Qz4d Qz195 Qz61.
Definition account_arena_deps := fold_left add_marked_routine
(List.map strlit ["mpt_fail";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_account_leaf"]) setup_arena_env.
Lemma account_deps_sound {F} : @arena_env F account_arena_deps.
Proof. exact (@fold_marked_env F _ _ (@setup_arena_checked F)). Qed.


Definition account_tail := match drop_declarations (function_body guestFn_decode_account_from_leaf) with
| Seq _ tail=>tail|_=>panLang.Skip end.
Lemma account_tail_preserves {F} : @arena_effect F account_tail.
Proof. apply (arena_check_sound _ account_deps_sound);vm_compute;reflexivity. Qed.
Definition catch_rlp_code cost dst f args := Call (Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w cost)])))) f args : prog 64.
Lemma after_caught_rlp_code {F} cost dst f args tail (s t:state 64 F) out :
code s=guest_table ->
evaluate(Seq (catch_rlp_code cost dst f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code guest_table f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
unfold catch_rlp_code in E;rewrite (evaluate_eqn (Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
rewrite C in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(Call _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(Call _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;exact (mpt_fail_cannot_finish handler _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) H I).
Qed.


Lemma account_decode_preserves {F} : @arena_call_effect F (strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert (D:FLOOKUP guest_table (strlit "decode_account_from_leaf")=Some ([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (err & z & _ & T & ->).
match type of T with evaluate(_,?entry)=_ =>
destruct (after_caught_rlp_code 20 (strlit "it") (strlit "rlp_decode_fully") _ account_tail entry z v (proj1 M) T)
as (args & pc & locals & rt & item & out & _ & found & call & tail);
assert (kept:guest_arenas out) by
(exact (account_deps_sound (strlit "rlp_decode_fully") ltac:(vm_compute;reflexivity) args pc locals rt found (dec_clock entry) out item M A call)) end.
match type of tail with evaluate(_,?entry)=_=>exact (account_tail_preserves entry z _ (mapped_preserved _ _ _ _ call M) kept tail I) end.
Qed.

Definition with_account_decoder name :=
if decide (name=strlit "decode_account_from_leaf") then true else account_arena_deps name.
Lemma with_account_decoder_sound {F} : @arena_env F with_account_decoder.
Proof.
intros f;unfold with_account_decoder;destruct (decide _) as [->|diff];[intros _;exact account_decode_preserves|apply account_deps_sound].
Qed.
Definition storage_read_effects := add_arena_routine with_account_decoder (strlit "ws_get_account_optional").
Lemma storage_read_effects_sound {F} : @arena_env F storage_read_effects.
Proof. apply extend_arena_env,with_account_decoder_sound. Qed.
End Qz19b.

Module Qz19c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.


Definition storage_read_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (put_ordered ordinary (strlit "ws_storage_trie") storage_trie_work)
storage_read_effects (Bind (Bind (Sequence Plain LastBind))) (function_body guestFn_ws_get_storage).
Definition storage_read_work := match storage_read_quote with Some n=>n|None=>0 end.


Local Opaque affine_prices storage_read_work storage_trie_work.
End Qz19c.

Module Qz19d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Section PathPrice.
Variable ordinary prefixes : mlstring->option N.
Variable allow : mlstring->bool.
Variable target : mlstring.
Variable target_price : N.
Fixpoint priced_path (p:prog 64) : option N :=
match p with
| Dec _ _ _ q=>prefix_grade (statement_steps p) (priced_path q)
| Seq x y=>if arena_check allow x then prefix_grade 1 (sum_grades (normal_quote ordinary x) (priced_path y)) else None
| DecCall _ _ f _ q=>if decide (f=target) then prefix_grade (statement_steps p) (sum_grades (Some target_price) (normal_quote ordinary q))
else if call_keeps allow f then prefix_grade (statement_steps p) (sum_grades (prefixes f) (priced_path q)) else None
| _=>None end.
Local Opaque normal_quote call_keeps arena_check.


End PathPrice.
Definition path_price ordinary := priced_path ordinary ordinary.



Definition runtime_effects := fold_left add_arena_routine
(List.map strlit ["htab_get";"htab_has";"sk_make";"stor_lookup";"record_pre_state_read";"stack_pop";"st_be32";"st_be64";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"])
storage_read_effects.
Lemma runtime_effects_sound {F} : @arena_env F runtime_effects.
Proof. exact (@fold_arena_env F _ _ (@storage_read_effects_sound F)). Qed.












Definition current_overhead := 39813036929749800237961529346879295332800.
Definition original_overhead := 19906518464874900119773974669884461661472.




Local Opaque path_price affine_prices storage_read_work.








Definition current_work := current_overhead+storage_read_work.
End Qz19d.

Module Qz19e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196.
Import Qz19d Qzf5 Qz19b Qz199.
Definition node_effects name :=
if decide (name=strlit "_decode_witness_node") then true else runtime_effects name.
Lemma node_effects_sound {F} : @arena_env F node_effects.
Proof.
intros f;unfold node_effects;destruct (decide _) as [->|diff];[intros _|apply runtime_effects_sound].
intros vs p ls sh L s t v M (hp & fp & sp & P & O) Run.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct (witness_node_restores entry t hp fp sp v M P O Run) as (next & Pt & Ot);exists next,fp,sp;auto end.
Qed.
Definition sstore_effects := fold_left add_marked_routine
(List.map strlit ["max";"check_gas";"require_not_static";"nodedb_lookup";"decode_witness_to_mpt";
"ws_storage_root_of";"ws_storage_trie";"ws_get_storage";"get_storage_original"]) node_effects.
Lemma sstore_effects_sound {F} : @arena_env F sstore_effects.
Proof. exact (@fold_marked_env F _ _ (@node_effects_sound F)). Qed.
End Qz19e.

Module Qz19f.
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

Import Qzc8 Qzc7.



Definition unresolved_bytes : list nat := [84;85;240;241;242;244;245;250]%nat.
Definition access_cap (op:N) :=
if List.existsb (Nat.eqb (N.to_nat op)) pending_normal_bytes then 25591743792530026171549954532815583050611813178151722666355822
else normal_byte_cap op.
Definition access_check m b :=
match normal_dispatch_price m (N.of_nat b) with
|Some n=>n<=?access_cap (N.of_nat b)|None=>List.existsb (Nat.eqb b) unresolved_bytes end.
End Qz19f.
