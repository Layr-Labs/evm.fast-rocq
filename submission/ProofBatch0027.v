From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0004 ProofBatch0007 ProofBatch0010 ProofBatch0026 ProofBatch0011 ProofBatch0014 ProofBatch0006 ProofBatch0020 ProofBatch0001 ProofBatch0013 ProofBatch0015 ProofBatch0016 ProofBatch0022 ProofBatch0021 ProofBatch0025 ProofBatch0023 ProofBatch0012 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module Qz360.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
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
End Qz360.

Module Qz361.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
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
End Qz361.

Module Qz362.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5 Qz1c4 Qze7 Qz8c Qz81 Qze3 Qz1 Qz5c Qz50 Qz51 Qzd4 Qz3 Qz5 Qzf0 Qze0 Qz289 Qz1c6 Qzd0.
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















Import lemmas.
Import Qzf7.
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
End Qz362.

Module Qz363.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz361 Qz362.
Import panProps.



Lemma tail_never_normal {F} f es (s t:state 64 F): evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_)) as [[r|] u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End Qz363.

Module Qz364.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz7c Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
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
End Qz364.

Module Qz365.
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
Import Qz5e Qz38 Qz5d Qz5 Qz3 Qz0.
Import Ast.

Import Qz1ab Qz40 Qz42.
Import Qz1ac Qz1fd.
Import Qz73 Qzf0 Qz1fe Qz4a.
Lemma ordinary_while {F} g b:(forall (s t:state 64 F) r,evaluate(b,s)=(r,t) ->ordinary_exit r) ->
forall (s t:state 64 F) r,evaluate(While g b,s)=(r,t) ->ordinary_exit r.
Proof.
intros Body s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _) in E;[|injection E as <- _;exact Logic.I];destruct(clock s=?0) eqn:Clock;[injection E as <- _;exact Logic.I|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(b,dec_clock s)) as [[o|] u] eqn:Step.
- pose proof(Body _ _ _ Step) as Flow;destruct o;try contradiction;injection E as <- _;exact Logic.I.
- pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [dec_clock set_clock clock] in Used;exact(IH(clock u) ltac:(lia) u eq_refl t r E).
Qed.
Fixpoint ordinary_or_raise (p:prog 64) : bool :=
match p with While _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ordinary_or_raise q
| Seq x y | If _ x y=>ordinary_or_raise x && ordinary_or_raise y
| panLang.Call (Some(_,None)) _ _|panLang.Skip|Raise _ _=>true
| _=>ordinary_code p end.
Lemma ordinary_or_raise_sound {F} p : ordinary_or_raise p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [ordinary_or_raise];intros H st t r E;try solve [exact (ordinary_code_sound _ H _ _ _ E)|discriminate H].
all: try solve [eapply (ordinary_while _ _ (IHp H));exact E].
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
- destruct(FLOOKUP _ _),(eval st e);try solve [injection E as <- _;exact Logic.I];destruct(_ && _)%bool;injection E as <- _;exact Logic.I.
Qed.
Definition list_count_expr:exp 64:=RField 1 (Var Local(strlit "lst")).
Definition list_guard:=Cmp Lower (Var Local(strlit "i")) list_count_expr.


Local Opaque evaluate.
Definition descriptor_table_rank {F} name key (s:state 64 F):=1+match eval s (table_address name key) with
|Some(Val(Word w))=>arena_rank w 16|_=>0 end.
Lemma completed_descriptor_table {F} name key b (s t:state 64 F) i count:
framed name b=true ->nested_stride key b=Some 1 ->ordinary_or_raise b=true ->
@inside_table F name key b ->mapped s ->has_word s key i ->
eval s (RField 1 (Var Local name))=Some(ValWord count) ->evaluate(While (Cmp asm.Lower (Var Local key)(RField 1(Var Local name))) b,s)=(None,t) ->
w2n count<=w2n i+(descriptor_table_rank name key s).
Proof.
intros Frame Inc Fall Inside;remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> M I Count E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s (Cmp asm.Lower (Var Local key)(RField 1(Var Local name)))=Some(ValWord(if w2n i <? w2n count then n2w 1 else n2w 0))).
{ cbn [eval];rewrite I;fold(eval s (RField 1 (Var Local name)));rewrite Count;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite G in E;destruct(N.ltb_spec (w2n i)(w2n count)) as [Lt|Done];[|lia].
destruct(clock s=?0) eqn:Zero;[discriminate E|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s)) as [o u] eqn:Step.
pose proof(ordinary_or_raise_sound _ Fall _ _ _ Step) as Ordinary.
destruct o as [res|];[destruct res;try contradiction;discriminate E|].
destruct(Inside (dec_clock s) u M Step) as (w & Addr & Room).
destruct(table_address_parts (dec_clock s) _ _ _ _ I Addr) as (p & Base & ->).
pose proof(nested_stride_sound _ _ _ Inc (dec_clock s) i I) as Next;rewrite Step in Next.
pose proof(table_base_preserved _ _ _ _ _ Frame Step Logic.I) as Same.
assert(Cu:eval u (RField 1 (Var Local name))=Some(ValWord count)) by
(cbn [eval] in Count |- *;rewrite(framed_sound _ _ Frame _ _ _ Step Logic.I);exact Count).
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock dec_clock set_clock] in Used.
pose proof(IH (clock u) ltac:(lia) u t (i+n2w 1)%w eq_refl (mapped_preserved _ _ _ _ Step M) Next Cu E) as Rest.
assert(Delta:(descriptor_table_rank name key u)<(descriptor_table_rank name key s)).
{ unfold descriptor_table_rank;rewrite(table_address_at u _ _ _ _ ltac:(rewrite Same;exact Base) Next),indexed_addr_advance.
unfold dec_clock in Addr;rewrite eval_set_clock in Addr;rewrite Addr;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact Room]. }
rewrite frame_slot_offset in Rest by (pose proof(w2n_lt count);lia);lia.
Qed.



Import Qze0 Qz173 Qzf7 Qz81 Qze3 Qz1c7 Qz4d Qzd0 Qz1c6 Qzdf Qz8f.




Definition decoder_return:prog 64:=panLang.Return(panLang.RStruct[Var Local(strlit "recs");list_count_expr]).
End Qz365.

Module Qz366.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz7c Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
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
End Qz366.

Module Qz367.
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
End Qz367.

Module Qz368.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz7c Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Definition result_call f args:prog 64 := panLang.Call (Some(Some(Local,strlit "res"),None)) (strlit f) args.
Definition branch_finish := Seq delete_child_store (result_call "_collapse_branch" [named "fnode"]).
Definition ext_args := [named "fnode";panLang.Load One(increment top_key(n2w 24));saved_slot;named "res"].
Definition ext_finish :=result_call "_delete_ext_finish" ext_args.
Definition frame_kind_guard := Cmp Equal (panLang.Load One(increment top_key(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches : unwind_finish=If frame_kind_guard ext_finish branch_finish.
Proof. reflexivity. Qed.
End Qz368.

Module Qz369.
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
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Definition frame_credit limit {F} (s:state 64 F):=
1+(limit-N.max scratchStart (local_index s "top"))/40.
End Qz369.

Module Qz36a.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.


Definition tx_field off:=panLang.Load One (Op asm.Add [Var Local(strlit "tx");Const(n2w off)]):exp 64.













Import Qz1c6.



Import alist.
Import Qz320 Qz56 Qz89 Qz76 Qz55 Qz1c7 Qz5c.
Definition tx_key:=strlit "tx".
Definition sender_key:=strlit "sender".
End Qz36a.

Module Qz36b.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz16 Qz41 Qz4a Qz18 Qz73 Qzf0.
Import Parameters SourceSemantics.


Definition token_address:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte token_address)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
















Import alist.
Import Qz1c5 Qz55 Qz56 Qz36a.
Definition data_site:=match declaration_named (strlit "data_cost") intrinsic_body with Some p=>p|None=>Skip end.
End Qz36b.

Module Qz36c.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient intrinsic_body with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.




Definition recipient_tail:=match recipient_site with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
End Qz36c.

Module Qz36d.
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
Import Qz5 Qz3 Qzc Qz10 Qz11 Qz1d2 Qz55 Qze0 Qz81 Qzf7 Qze7 Qz173 Qz1da.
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
End Qz36d.

Module Qz36e.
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
Import Qz5 Qz3.
Open Scope N_scope.
Import Qz76 Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qzc Qz10.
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
unfold checked_keys;apply (Qz76.fold_property (check_name key) (fun tab=>@global_env key F (enabled tab)));[apply check_name_sound|intros f Bad;discriminate Bad].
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
End Qz36e.

Module Qz36f.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Definition access_key:=strlit "access_list_cost".
Definition tokens_key:=strlit "tokens_in_access_list".


Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition price_loop:=match recipient_tail with Dec _ _ _ (Dec _ _ _ (Seq (If _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ l))) _) _))=>l|_=>Skip end.
Definition price_row:=match price_loop with While _ b=>b|_=>Skip end.
Example price_loop_form:price_loop=While (Cmp asm.Lower(loc "i")(loc "n")) price_row.
Proof. reflexivity. Qed.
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
Definition raw_price ws:=2900*list.LENGTH ws+2000*slots ws.
Definition list_tokens ws:=80*list.LENGTH ws+128*slots ws.




Lemma priced_loop {F} (s t:state 64 F) p i n a b:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "n")n ->
has_word s access_key(n2w a) ->has_word s tokens_key(n2w b) ->w2n i<=w2n n ->evaluate(price_loop,s)=(None,t) ->
exists ws,counted_rows(memory s)p(w2n n)(w2n i)ws /\
has_word t access_key(n2w(a+raw_price ws)) /\has_word t tokens_key(n2w(b+list_tokens ws)).
Proof.
remember(clock s) as fuel;revert s t i a b Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i a b -> M P I Nn A B In E;rewrite price_loop_form,evaluate_eqn in E;cbn [evaluate_body eval loc] in E;rewrite I,Nn in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection E as <-;exists [];split;[replace(w2n i) with(w2n n) by lia;constructor|];change(raw_price []) with 0;change(list_tokens []) with 0;rewrite !N.add_0_r;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(price_row,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(falls_through_sound price_row eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
destruct(priced_row (dec_clock s) u p i a b M P I A B Step) as (w & Inside & Read & Next & Raw & Tok & Mem).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") price_row eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:has_word u(strlit "n")n) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "n") price_row eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
destruct(IH(clock u) ltac:(lia) u t (i+n2w 1)%w _ _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pu Next Nu Raw Tok ltac:(lia) E) as (ws & Rows & EndA & EndB).
exists(w2n w::ws);split.
- constructor;[exact Lt|rewrite n2w_w2n;exact Inside|rewrite n2w_w2n;exact Read|rewrite <-Inc;change(memory u=memory s) in Mem;rewrite <-Mem;exact Rows].
- unfold raw_price,list_tokens,slots in *;cbn [list.LENGTH fold_right];split;
lazymatch goal with |- has_word _ ?key (n2w ?k)=>lazymatch goal with H:has_word t key (n2w ?v) |- _=>replace k with v by lia;exact H end end.
Qed.
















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
End Qz36f.

Module Qz370.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qzdf Qz42.
Open Scope N_scope.

Import Qze0.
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
End Qz370.

Module Qz371.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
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
Import Qz36f Qz50 Qz51.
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
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->Qz42.framed k copy_keys=true ->
FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(Qz42.framed_sound k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(write_row_count z u p i count);try exact End.
- unfold has_word;rewrite(Same (strlit "recs") ltac:(discriminate) ltac:(discriminate) eq_refl);exact P.
- unfold has_word;rewrite(Same (strlit "i") ltac:(discriminate) ltac:(discriminate) eq_refl);exact I.
- rewrite(same_count_field z s (Same slot_key ltac:(discriminate) ltac:(discriminate) eq_refl));exact Count.
Qed.
Import Qz370.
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
End Qz371.

Module Qz372.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Definition heap_at {F} (s:state 64 F) p:=FLOOKUP(globals s)heap_key=Some(ValWord p) /\w2n p<=w2n heap_limit.
Definition heap_grows {F} (s t:state 64 F):=forall p,heap_at s p ->exists q,heap_at t q /\w2n p<=w2n q.
Lemma heap_kept {F} (s t:state 64 F):FLOOKUP(globals t)heap_key=FLOOKUP(globals s)heap_key ->heap_grows s t.
Proof. intros G p (P & Limit);exists p;split;[split;[rewrite G;exact P|exact Limit]|lia]. Qed.
Lemma heap_grows_trans {F} (s u t:state 64 F):heap_grows s u ->heap_grows u t ->heap_grows s t.
Proof. intros A B p P;destruct(A _ P) as (q & Q & L);destruct(B _ Q) as (r & R & H);exists r;split;[exact R|lia]. Qed.
Definition slices_tail:=match function_body guestFn_rlp_list_to_slices with DecCall _ _ _ _ (DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition slice_readers:=check_name heap_key heap_readers (strlit "rlp_item_total_unchecked").
Lemma slices_heap_grows {F} (s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return ret),t) ->heap_grows s t.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & mid & last & Args & L & Call & Body & ->).
assert(Keep:enabled heap_readers(strlit "rlp_list_count")=true) by (vm_compute;reflexivity).
rewrite C in L;pose proof(heap_readers_sound _ Keep _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C Call) as G.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Cb:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (argv & pc' & ls' & sh' & result & done_ & finish & Args' & L' & Alloc & Tail & ->).
cbn [OPT_MMAP eval] in Args';unfold bound in Args';cbn [set_var set_locals locals] in Args';rewrite FLOOKUP_UPDATE in Args';destruct v as [[w]| |];try discriminate Args';injection Args' as <-.
unfold lookup_code in L';rewrite Cb,alloc_lookup_fields in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(w*n2w 16)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child done_ _ _ Cb Size Alloc) as (old & Read & Room & Lim & Val & Mem & Saved).
lazymatch type of Tail with evaluate(_,?st)=_=>set(post:=st) in * end.
assert(Env:@global_env heap_key F (enabled slice_readers)) by (apply check_name_sound,heap_readers_sound).
pose proof(full_globals_sound heap_key _ Env slices_tail ltac:(vm_compute;reflexivity) post finish _ (eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cb) Tail) as Finish.
intros p (Hp & Ok);change(FLOOKUP(globals mid)heap_key=Some(ValWord old)) in Read.
change(FLOOKUP(globals mid)heap_key=FLOOKUP(globals s)heap_key) in G;rewrite G,Hp in Read;injection Read as <-.
exists(heap_next p(w*n2w 16)%w);split;[split;[|exact Lim]|specialize(Room Ok);lia].
change(FLOOKUP(globals finish)heap_key=Some(ValWord(heap_next p(w*n2w 16)%w)));rewrite Finish.
change(FLOOKUP(globals done_)heap_key=Some(ValWord(heap_next p(w*n2w 16)%w)));rewrite Saved,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition row_readers:=check_name heap_key heap_readers (strlit "tx_list_item").
Definition slices_name:=strlit "rlp_list_to_slices".
Fixpoint heap_prefix (mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>heap_prefix mark q
|Seq a b=>call_global_check heap_key(enabled row_readers)a && heap_prefix mark b
|DecCall _ _ f _ q=>(bool_decide(f=slices_name) || enabled row_readers f) && heap_prefix mark q
|_=>false end.
Lemma heap_prefix_sound {F} mark q (v:state 64 F) p s:caller_path mark q v p s ->
heap_prefix mark p=true ->code s=guest_table ->heap_grows s v.
Proof.
intro Path;induction Path;intros Hcheck C.
- apply heap_kept;reflexivity.
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;exact(IHPath Hcheck C).
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as [Safe Rest].
eapply heap_grows_trans;[apply heap_kept;exact(full_globals_sound heap_key _ (check_name_sound _ _ _ (@heap_readers_sound F)) a Safe s mid _ C H0)|].
exact(IHPath Rest (eq_trans(evaluate_code_invariant _ _ _ _ H0) C)).
- cbn [heap_prefix] in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as [Safe Rest].
destruct H0 as (vs & A & L & Clock).
assert(Grow:heap_grows s mid).
{ apply Bool.orb_true_iff in Safe as [Is|Keep].
- apply bool_decide_spec in Is;subst f.
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(slices_heap_grows (set_locals ls(dec_clock s)) mid _ C H1).
- rewrite C in L;apply heap_kept.
exact(check_name_sound _ _ _ (@heap_readers_sound F) _ Keep _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C H1). }
eapply heap_grows_trans;[exact Grow|exact(IHPath Rest (eq_trans(evaluate_code_invariant _ _ _ _ H1) C))].
Qed.
Example decoded_row_grows:heap_prefix(binding_name "keys")access_outer=true.
Proof. vm_compute;reflexivity. Qed.
Theorem row_key_debit {F} (s t:state 64 F) p i hp:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->heap_at s hp ->
evaluate(access_outer,s)=(None,t) ->exists count next,
memory t(Qz36f.row_field p i)=panSem.Word count /\heap_at t next /\w2n hp+32*w2n count<=w2n next.
Proof.
intros M P I Heap E;destruct(decoded_row_allocation _ _ _ _ M P I E) as (k & count & old & next & Path & Read & Cell & Size & At & End & Limit & Debit).
destruct(heap_prefix_sound _ _ _ _ _ Path decoded_row_grows (proj1 M) hp Heap) as (q & (Q & Good) & Lower).
rewrite At in Q;injection Q as <-;specialize(Debit Good).
exists count,next;split;[exact Cell|split;[split;assumption|lia]].
Qed.
Import Qz36f Qz8f.
Inductive decoded_rows {F} (p:word 64):state 64 F ->word 64->list N->state 64 F->Prop:=
|rows_done s i:decoded_rows p s i [] s
|row_written s i u w rest t:evaluate(access_outer,dec_clock s)=(None,u) ->
memory u(row_field p i)=panSem.Word w ->
decoded_rows p u (i+n2w 1)%w rest t ->decoded_rows p s i (w2n w::rest)t.
Theorem decoded_keys_budget {F} (s t:state 64 F) p i hp:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->heap_at s hp ->forall n,eval s list_count_expr=Some(ValWord n) ->w2n i<=w2n n ->
evaluate(While list_guard access_outer,s)=(None,t) ->
exists ws next,decoded_rows p s i ws t /\heap_at t next /\w2n hp+32*slots ws<=w2n next /\ w2n i+list.LENGTH ws=w2n n.
Proof.
remember(clock s) as fuel;revert s t i hp Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i hp -> M P I Heap n Count Fits E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s list_guard=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by (unfold list_guard;cbn [eval];rewrite I;fold(eval s list_count_expr);rewrite Count;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection E as <-;exists [],hp;split;[constructor|split;[exact Heap|cbn [slots fold_right list.LENGTH];lia]]. }
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_outer,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_outer eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
destruct(row_key_debit (dec_clock s) u p i hp M P I Heap Step) as (count & mid & W & Hm & Debit).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_outer eq_refl _ _ _ Step Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;pose proof(w2n_lt n);lia).
assert(Cu:eval u list_count_expr=Some(ValWord n)) by (unfold list_count_expr in *;cbn [eval] in Count |- *;rewrite(Qz42.framed_sound(strlit "lst") access_outer eq_refl _ _ _ Step Logic.I);exact Count).
destruct(IH (clock u) ltac:(lia) u t (i+n2w 1)%w mid eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pu Next Hm n Cu ltac:(lia) E) as (ws & fin & Rows & Hf & Total & Nr).
exists(w2n count::ws),fin;split;[eapply row_written;eassumption|split;[exact Hf|split;[change(w2n hp+32*(w2n count+slots ws)<=w2n fin);lia|cbn [list.LENGTH];lia]]].
Qed.
Definition access_decoder:=function_body guestFn_decode_access_list.
Definition access_loop:=While list_guard access_outer.



Inductive row_prefix {F}:state 64 F->word 64->state 64 F->word 64->Prop:=
|prefix_empty s i:row_prefix s i s i
|prefix_write s i u j v:row_prefix s i u j ->evaluate(access_outer,dec_clock u)=(None,v) ->
row_prefix s i v (j+n2w 1)%w.
End Qz372.

Module Qz373.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.
Import Qz36a Qze6 Qz50 Qzd4 Qz17d Qz1c6 Qzf0 Qz67 Qz41 Qz16 Qz1c7.
Import Qz18 Qz365 Qz40 Qz64 Qz1c Qzfc Qz2e9 Qz8f.
Import Qz55 Qz56.
Section ReturningFrame.
Context {F:Type} (allow:mlstring->bool) (reject:exp 64->bool) (selected:panSem.v 64->Prop).
Hypothesis Env:@read_env F allow.
Hypothesis Reject:forall e,reject e=true ->forall (s:state 64 F) v,eval s e=Some v ->~selected v.
Fixpoint returning_frame (p:prog 64):bool:=
if read_only allow p then true else if all_returns reject p then true else
match p with Seq a b=>read_only allow a && returning_frame b
|Dec _ _ _ b=>returning_frame b|_=>false end.
Lemma returning_frame_sound p:returning_frame p=true ->forall (s t:state 64 F) v,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return v),t) ->selected v ->memory_globals t=memory_globals s.
Proof.
induction p;cbn [returning_frame];intros Check st fin val C Run Sel;
repeat match type of Check with context[if ?b then true else _]=>destruct b eqn:? in Check;
[solve [eapply read_only_sound;eassumption|exfalso;eapply(all_returns_sound reject (fun v=>~selected v) Reject);eassumption]|] end;
try discriminate Check.
- destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & _ & Body & ->);exact(IHp Check (set_var m v st) u val C Body Sel).
- apply Bool.andb_true_iff in Check as [A B];rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[r|] u] eqn:L.
+ injection Run as -> ->;exact(read_only_sound _ Env _ A _ _ _ C L).
+ rewrite(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ L) C) Run Sel);exact(read_only_sound _ Env _ A _ _ _ C L).
Qed.
End ReturningFrame.
Definition list_return (e:exp 64):=match e with panLang.RStruct(Const w::_)=>bool_decide(w=n2w 1)|_=>false end.


Example scalar_item_check:returning_frame rlp_length_env list_return (function_body guestFn_rlp_item)=true.
Proof. vm_compute;reflexivity. Qed.





Definition list_result (v:panSem.v 64):=exists tail,v=panSem.RStruct(ValWord(n2w 1)::tail).
Local Lemma list_return_tag {F} e:list_return e=true ->forall (s:state 64 F) v,eval s e=Some v ->list_result v.
Proof.
destruct e;try discriminate;destruct l as [|h tl];try discriminate;destruct h;try discriminate.
cbn [list_return];intro H;apply bool_decide_spec in H;subst;intros s v E.
cbn [eval OPT_MMAP option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s)tl) as [vs|];[injection E as <-|discriminate E];exists vs;reflexivity.
Qed.
Lemma nonlist_item_preserves {F} (s t:state 64 F) v:
code s=guest_table ->evaluate(function_body guestFn_rlp_item,s)=(Some(panSem.Return v),t) ->
~list_result v ->memory_globals t=memory_globals s.
Proof. apply(returning_frame_sound rlp_length_env list_return (fun v=>~list_result v) rlp_length_read_only);[intros e Q u w V No;apply No;exact(list_return_tag _ Q u _ V)|exact scalar_item_check]. Qed.
Definition scalar_tail:=match function_body guestFn_tx_scalar_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma scalar_decoder_preserves {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_item,s)=(Some(panSem.Return out),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
assert(No:~list_result val).
{ intros(tail & ->);cbn [eval set_var set_locals locals] in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true) by (apply N.ltb_lt;unfold list.LENGTH;cbn [List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(nonlist_item_preserves (set_locals ls(dec_clock s)) _ _ C Call No) as MG.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Pure:read_only no_reads scalar_tail=true) by reflexivity.
pose proof(read_only_sound _ (@no_reads_sound F) _ Pure start u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Finish.
exact(eq_trans Finish MG).
Qed.
End Qz373.

Module Qz374.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Lemma descriptor_store_inside {F} (s t:state 64 F) arr i:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")i ->evaluate(slice_iteration,s)=(None,t) ->
sourceBase<=w2n(indexed_word arr i 16)<heapEnd.
Proof.
intros M A I E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & mid & last & _ & _ & Call & Write & _).
lazymatch type of Write with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Write) as (u & First & _);destruct(stored_value _ _ _ _ First) as (value & V).
destruct(op_returns_word _ _ _ _ V) as (w & ->).
assert(Keep:forall k,k<>strlit "total" ->FLOOKUP(locals start)k=FLOOKUP(locals s)k) by
(intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(A':has_word start(strlit "arr")arr) by (unfold has_word;rewrite Keep by discriminate;exact A).
assert(I':has_word start(strlit "i")i) by (unfold has_word;rewrite Keep by discriminate;exact I).
destruct(stored_word _ _ _ _ _ _ (indexed_eval _ _ _ _ _ 16 A' I') V First) as (Inside & _).
change(memaddrs mid(indexed_word arr i 16)) in Inside.
rewrite(proj1(evaluate_invariants _ _ _ _ Call)) in Inside;change(memaddrs s(indexed_word arr i 16)) in Inside;rewrite(proj2 M) in Inside.
destruct(ordinary_cell _ Inside);lia.
Qed.
Lemma slice_writes_limit {F} (s t:state 64 F) arr i count:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")i ->has_word s(strlit "count")count ->
evaluate(slices_loop,s)=(None,t) ->w2n count<=w2n i+arena_rank(indexed_word arr i 16)16.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> M A I C E;unfold slices_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite C,I in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n i)(w2n count)) as [Lt|Ge];[|lia].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(slice_iteration,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Flow;destruct r;contradiction || discriminate E. }
pose proof(descriptor_store_inside (dec_clock s) u arr i M A I Step) as Valid.
destruct(descriptor_step_write (dec_clock s) u arr i (proj1 M) A I Step) as (_ & Next & _).
assert(Au:has_word u(strlit "arr")arr) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "arr") slice_iteration eq_refl _ _ _ Step Logic.I);exact A).
assert(Cu:has_word u(strlit "count")count) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "count") slice_iteration eq_refl _ _ _ Step Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock set_clock dec_clock] in Cl.
pose proof(IH(clock u) ltac:(lia) u t _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Au Next Cu E) as Bound.
rewrite indexed_addr_advance,N.mul_1_l in Bound;rewrite frame_slot_offset in Bound by (pose proof(w2n_lt count);lia).
pose proof(arena_rank_decreases (indexed_word arr i 16) 16 ltac:(split;reflexivity || discriminate) Valid);lia.
Qed.
Definition write_slices:=Seq slices_loop(panLang.Return(panLang.RStruct[loc "arr";loc "count"])).
Definition init_slices:=Dec(strlit "i")One(Const(n2w 0))(Dec(strlit "off")One(Const(n2w 0)) write_slices).
Example writes_path:prefix_target (decl_name "i") [] (function_body guestFn_rlp_list_to_slices)=Some init_slices.
Proof. reflexivity. Qed.
Lemma returned_slice_capacity {F} (s t:state 64 F) arr count:
mapped s ->evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord arr;ValWord count])),t) ->
w2n count<=window_budget 16.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ writes_path _ _ _ _ _ (reached_root _ s) E) as (b & fin & R & _ & B).
destruct(returned_decl _ _ _ _ _ _ _ B) as (v & u & [= <-] & U & _).
destruct(returned_decl _ _ _ _ _ _ _ U) as (v & z & [= <-] & Both & _).
lazymatch type of Both with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) Both) as (last & Loop & Ret).
apply returned_expression in Ret;cbn [eval OPT_MMAP loc] in Ret.
destruct(FLOOKUP(locals last)(strlit "arr")) as [a|] eqn:A;[|discriminate Ret];destruct(FLOOKUP(locals last)(strlit "count")) as [n|] eqn:N;[|discriminate Ret];injection Ret as -> ->.
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(Qz42.framed_sound (strlit "arr") slices_loop eq_refl _ _ _ Loop Logic.I) in A.
rewrite(Qz42.framed_sound (strlit "count") slices_loop eq_refl _ _ _ Loop Logic.I) in N.
pose proof(slice_writes_limit entry last arr (n2w 0) count Mb A I N Loop) as Bound.
change(w2n(n2w 0:word 64)) with 0 in Bound;rewrite N.add_0_l in Bound.
eapply N.le_trans;[exact Bound|];unfold arena_rank,window_budget;apply N.le_trans with ((heapEnd-sourceBase+(16-1))/16);[apply N.Div0.div_le_mono;lia|lia].
Qed.
Theorem bounded_slices_frame {F} (s t:state 64 F) hp fp sp out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count<=window_budget 16 /\slices_frame s t hp fp sp(w2n count).
Proof.
intros M P O E;destruct(slices_return_frame _ _ _ _ _ _ M P O E) as (count & -> & Frame).
pose proof(returned_slice_capacity _ _ _ _ M E) as Size.
exists count;split;[reflexivity|split;[exact Size|apply Frame;change(w2n count<=1944059872) in Size;change(w2n count*16<2^64);lia]].
Qed.
End Qz374.

Module Qz375.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Lemma earlier_count_separate p j i off:
w2n j<w2n i ->w2n i<=window_budget 16 ->off<=16 ->
row_field p j<>(indexed_word p i 24+n2w off)%w.
Proof.
intros Lt Cap Off E;unfold row_field,indexed_word in E.
replace j with (n2w(w2n j):word 64) in E by apply n2w_w2n.
replace i with (n2w(w2n i):word 64) in E by apply n2w_w2n.
rewrite <-WORD_ADD_ASSOC,!word_mul_n2w,!word_add_n2w in E.
change(window_budget 16) with 1944059872 in Cap.
apply (proj1(offset_equal p (w2n j*24+16) (w2n i*24+off) ltac:(change(dimword 64) with (2^64);lia) ltac:(change(dimword 64) with (2^64);lia))) in E;lia.
Qed.
Lemma finish_record_outside {F} (s t:state 64 F) p i cell addr keys count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
has_word s(strlit "keys")keys ->eval s slot_count=Some(ValWord count) ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->evaluate(finish_record,s)=(None,t) ->
memory t cell=memory s cell.
Proof.
intros P I Address Keys Count Sep E;destruct(normal_decl _ _ _ _ _ _ E) as (base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (u & First & T);destruct(seq_done _ _ _ _ T) as (v & Second & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Third & End).
assert(R:has_word start(strlit "rec")(indexed_word p i 24)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word start(strlit "addr")addr) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu;pose proof(proj1(store_keeps_bindings _ _ _ _ Second)) as Lv.
assert(Ru:has_word u(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lu;exact R).
assert(Rv:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lv;exact Ru).
assert(K:has_word u(strlit "keys")keys) by (unfold has_word;rewrite Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Lv,Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ (loc "addr") _ addr (increment_eval _ _ _ (n2w 0) R) Addr First) as (_ & _ & F0).
destruct(stored_word _ _ _ (loc "keys") _ keys (increment_eval _ _ _ (n2w 8) Ru) K Second) as (_ & _ & F8).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Rv) Ct Third) as (_ & _ & F16).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
change(memory z cell=memory start cell).
rewrite F16,F8,F0;try reflexivity;apply Sep;cbn;auto.
Qed.


Theorem fixed_bytes_frame {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return out),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
assert(No:~list_result val).
{ intros(tail & ->);cbn [eval set_var set_locals locals] in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0 <? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true) by (apply N.ltb_lt;unfold list.LENGTH;cbn [List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(nonlist_item_preserves (set_locals ls(dec_clock s)) z _ C Call No) as Pure.
lazymatch type of Body with evaluate(?p,?st)=_=>pose proof(read_only_sound _ (@no_reads_sound F) p eq_refl st u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Tail end.
exact(eq_trans Tail Pure).
Qed.
Import Qzfd Qz8f Qz9d.
Lemma copied_key_preserves {F} (s t:state 64 F) keys j a:
code s=guest_table ->has_word s(strlit "keys")keys ->has_word s(strlit "j")j ->
w2n keys+32*w2n j+32<=dimword 64 ->w2n a+8<=w2n keys ->
evaluate(access_inner,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C Keys J Room Below E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
assert(K:has_word start(strlit "keys")keys) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(I:has_word start(strlit "j")j) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
assert(S:FLOOKUP(locals start)(strlit "k")=Some val) by (unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as (args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval start)[indexed_address(strlit "keys")(strlit "j")32;loc "k";Const(n2w 32)]=Some args) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite(indexed_eval _ _ _ _ _ 32 K I),S in Args;injection Args as <-.
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Dst:has_word child(strlit "dst")(indexed_word keys j 32)) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word child(strlit "n")(n2w 32)) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Addr:w2n(indexed_word keys j 32)=w2n keys+32*w2n j).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n j*32)) by lia;rewrite N.mod_small by lia;lia. }
pose proof(copied_range child fin _ 32 rv Dst N ltac:(vm_compute;reflexivity) ltac:(rewrite Addr;lia) Run a ltac:(left;rewrite Addr;lia)) as Clean.
exact(eq_trans Clean (f_equal(fun mg=>fst mg a)Data)).
Qed.
Theorem key_loop_preserves {F} (s t:state 64 F) keys j count a:
code s=guest_table ->has_word s(strlit "keys")keys ->has_word s(strlit "j")j ->
eval s slot_count=Some(ValWord count) ->w2n keys+32*w2n count<=dimword 64 ->
w2n a+8<=w2n keys ->evaluate(copy_keys,s)=(None,t) ->memory t a=memory s a.
Proof.
remember(clock s) as fuel;revert s t j Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t j -> C K J Count Room Below E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn [evaluate_body loc eval] in E;rewrite J in E;fold(eval s slot_count) in E;rewrite Count in E.
cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n j)(w2n count)) as [Lt|Ge];[|injection E as <-;reflexivity].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_inner,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_inner eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
pose proof(copied_key_preserves (dec_clock s) u keys j a C K J ltac:(lia) Below Step) as Here.
pose proof(nested_stride_sound (strlit "j") access_inner 1 eq_refl (dec_clock s) j J) as Next;rewrite Step in Next.
assert(Ku:has_word u(strlit "keys")keys) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "keys") access_inner eq_refl _ _ _ Step Logic.I);exact K).
assert(Cu:eval u slot_count=Some(ValWord count)) by (rewrite(same_count_field u (dec_clock s) (Qz42.framed_sound slot_key access_inner eq_refl _ _ _ Step Logic.I));exact Count).
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
exact(eq_trans(IH(clock u) ltac:(lia) u t _ eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Ku Next Cu Room Below E) Here).
Qed.
Theorem allocated_keys_outside {F} (s t:state 64 F) p i cell addr hp:
mapped s ->heap_at s hp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(keys_bind,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M (Hp & Good) P I Address Sep Below E.
destruct(keys_heap_debit _ _ M E) as (count & old & next & Count & SizeCap & At & End & Limit & Debit).
rewrite Hp in At;injection At as <-;specialize(Debit Good).
assert(Room:w2n hp+32*w2n count<=dimword 64) by (pose proof(w2n_lt next);lia).
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ _ (proj1 M) Size Call) as (base & Read & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)heap_key=Some(ValWord base)) in Read;rewrite Hp in Read;injection Read as <-.
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Both) as (z & Loop & Finish).
assert(J0:has_word start(strlit "j")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word start(strlit "keys")hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start slot_count=Some(ValWord count)) by (rewrite(same_count_field start s ltac:(unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
pose proof(key_loop_preserves start z hp _ count _ (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) K J0 Ns Room Below Loop) as Clean.
assert(Kept:forall k,Qz42.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k) by (intros k Ok;exact(Qz42.framed_sound k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u cell=memory s cell);rewrite(finish_record_outside z u p i cell addr hp count);try assumption.
- rewrite Clean;exact(f_equal(fun m=>m cell)Mem).
- unfold has_word;rewrite(Kept (strlit "recs") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold has_word;rewrite(Kept (strlit "i") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold has_word;rewrite(Kept (strlit "addr") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold has_word;rewrite(Kept (strlit "keys") eq_refl);exact K.
- rewrite(same_count_field z start (Kept slot_key eq_refl));exact Ns.
Qed.
End Qz375.

Module Qz376.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Definition protected_transition {F} (s t:state 64 F) a:=forall hp fp sp,
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n a+8<=w2n hp ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Lemma transitive_protection {F} (s u t:state 64 F) a:protected_transition s u a ->protected_transition u t a ->protected_transition s t a.
Proof.
intros A B hp fp sp Ptr Ok Low;destruct(A _ _ _ Ptr Ok Low) as (q & Q & O & Grow & Mem).
destruct(B _ _ _ Q O ltac:(lia)) as (r & R & O' & Grow' & Mem');exists r;split;[exact R|split;[exact O'|split;[lia|congruence]]].
Qed.
Local Lemma same_protection {F} (s t:state 64 F) a:memory_globals t=memory_globals s ->protected_transition s t a.
Proof.
intros G hp fp sp P O Low;unfold memory_globals in G;injection G as Mem G.
exists hp;split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Lemma list_item_frame {F}:@frame_call F (strlit "tx_list_item").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_tx_list_item) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_tx_list_item body];rlp_frame_effect (@item_framed F).
Qed.
Lemma fixed_item_frame {F}:@frame_call F (strlit "tx_fixed_bytes").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (function_body guestFn_tx_fixed_bytes) One).
- exact fixed_bytes_lookup.
- unfold function_body;cbn [guestFn_tx_fixed_bytes body];rlp_frame_effect (@item_framed F).
Qed.
Definition prefix_callee f:=bool_decide(f=strlit "rlp_item" \/f=strlit "tx_fixed_bytes" \/f=strlit "tx_list_item" \/f=slices_name).
Lemma protected_callee {F} f (vs:list(panSem.v 64)) pc ls sh (s t:state 64 F) v a:
prefix_callee f=true ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->mapped s ->
evaluate(pc,s)=(Some(panSem.Return v),t) ->protected_transition s t a.
Proof.
intros Check L M E hp fp sp P O Low;unfold prefix_callee in Check;apply bool_decide_spec in Check.
destruct Check as [->|[->|[->| ->]]].
all:try solve [
assert(Pre:Qz90.framed s s hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]);
first [pose proof(item_framed _ _ _ _ L s s t hp fp sp v Pre E) as Fm|pose proof(fixed_item_frame _ _ _ _ L s s t hp fp sp v Pre E) as Fm|pose proof(list_item_frame _ _ _ _ L s s t hp fp sp v Pre E) as Fm];
destruct Fm as (_ & _ & Ptr & (_ & _ & Below) & _);exists hp;split;[exact Ptr|split;[exact O|split;[lia|apply Below;destruct O as (_ & H & H' & _);lia]]]].
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bounded_slices_frame _ _ _ _ _ _ M P O E) as (n & _ & Cap & Room & Ptr & Ord & (_ & _ & Below) & _).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|apply Below;lia]]].
Qed.
Fixpoint prefix_protects (mark:prog 64->bool) (p:prog 64):bool:=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_protects mark q
|Seq a b=>read_only no_reads a && prefix_protects mark b
|DecCall _ _ f _ q=>prefix_callee f && prefix_protects mark q
|_=>false end.
Lemma checked_protection {F} mark q (v:state 64 F) p s a:caller_path mark q v p s ->
prefix_protects mark p=true ->mapped s ->protected_transition s v a.
Proof.
intro Path;induction Path;intros Check M.
- apply same_protection;reflexivity.
- cbn [prefix_protects] in Check;rewrite H in Check;exact(IHPath Check M).
- cbn [prefix_protects] in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as (Safe & Rest).
apply(transitive_protection _ mid _ _);[apply same_protection;exact(read_only_sound _ (@no_reads_sound F) _ Safe _ _ _ (proj1 M) H0)|exact(IHPath Rest (mapped_preserved _ _ _ _ H0 M))].
- cbn [prefix_protects] in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as (Safe & Rest).
destruct H0 as (vs & Args & L & Cl);rewrite(proj1 M) in L.
apply(transitive_protection _ mid _ _);[exact(protected_callee _ _ _ _ _ (set_locals ls(dec_clock s)) mid _ _ Safe L M H1)|exact(IHPath Rest (mapped_preserved _ (set_locals ls(dec_clock s)) _ _ H1 M))].
Qed.
Example key_prefix_frame:prefix_protects(binding_name "keys")access_outer=true.
Proof. reflexivity. Qed.
Fixpoint ends_with_word (mark:prog 64->bool) key known (p:prog 64):bool:=
if mark p then known else match p with
|Dec x sh _ q |DecCall x sh _ _ q=>ends_with_word mark key (if decide(x=key) then bool_decide(sh=One) else known) q
|Seq a b=>ends_with_word mark key (known && Qz42.framed key a) b
|_=>false end.
Lemma path_word {F} mark key q (v:state 64 F) p s:caller_path mark q v p s ->
forall known,ends_with_word mark key known p=true ->(known=true ->exists w,has_word s key w) ->
exists w,has_word v key w.
Proof.
intro Path;induction Path;intros known Check Prev;cbn [ends_with_word] in Check.
- destruct q;cbn [ends_with_word] in Check;rewrite H in Check;apply Prev,Check.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key)) as [->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(shaped_one _ Sh) as (w & ->).
exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good) as (w & W);exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];intro Both;apply Bool.andb_true_iff in Both as (Good & Frame).
destruct(Prev Good) as (w & W);exists w;unfold has_word;rewrite(Qz42.framed_sound key a Frame _ _ _ H0 Logic.I);exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key)) as [->|Ne].
+ intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(shaped_one _ Sh) as (w & ->).
exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ intro Good;destruct(Prev Good) as (w & W);exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Example address_at_keys:ends_with_word(binding_name "keys")(strlit "addr")false access_outer=true.
Proof. change(bool_decide(One=One)=true);apply bool_decide_spec;reflexivity. Qed.
Import Qz370.
Theorem access_row_disjoint_cell {F} (s t:state 64 F) hp fp sp p i cell:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
(forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->
evaluate(access_outer,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M Ptr O P I Sep Low E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
destruct(checked_protection _ _ _ _ _ _ Path key_prefix_frame M _ _ _ Ptr O Low) as (h & Pk & Ok & Grow & Clean).
destruct(path_word _ _ _ _ _ _ Path false address_at_keys ltac:(discriminate)) as (addr & Addr).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Heap:heap_at k h) by (split;[apply Pk|exact(proj1(proj2 Ok))]).
assert(Pk':has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
pose proof(allocated_keys_outside k last p i cell addr h Mk Heap Pk' Ik Addr Sep ltac:(lia) Body) as Kept.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exact(eq_trans (f_equal(fun mg=>fst mg cell) Mem)(eq_trans Kept Clean)).
Qed.
Theorem access_row_keeps_earlier_count {F} (s t:state 64 F) hp fp sp p i j:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
w2n j<w2n i ->w2n i<=window_budget 16 ->w2n(row_field p j)+8<=w2n hp ->
evaluate(access_outer,s)=(None,t) ->memory t(row_field p j)=memory s(row_field p j).
Proof.
intros M Ptr O P I Lt Cap Low E;apply(access_row_disjoint_cell _ _ _ _ _ _ _ _ M Ptr O P I);[|exact Low|exact E].
intros off [<-|[<-|[<-|[]]]];apply earlier_count_separate;assumption || discriminate || reflexivity.
Qed.
Import Qz16a.
Lemma copied_key_globals {F} (s t:state 64 F):code s=guest_table ->
evaluate(access_inner,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->.
pose proof(fixed_bytes_frame (set_locals ls(dec_clock s)) _ _ C Call) as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Body) as (u & Copy & Advance);destruct(assignment_state _ _ _ _ Advance) as (x & _ & ->).
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as (args & fn & params & sh & rv & fin & Args & Look & Run & _ & ->).
assert(Cs:code start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C).
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs D Look) as ->.
exact(eq_trans(memcpy_globals (set_locals params(dec_clock start)) fin _ Cs Run)(f_equal snd Data)).
Qed.
Lemma copied_loop_globals {F} (s t:state 64 F):code s=guest_table ->evaluate(copy_keys,s)=(None,t) ->globals t=globals s.
Proof.
remember(clock s) as fuel;revert s t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t -> C E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[|injection E as <-;reflexivity].
destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(access_inner,dec_clock s)) as [[res|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound access_inner eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock set_clock dec_clock] in Used.
exact(eq_trans(IH(clock u) ltac:(lia) u t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) E)(copied_key_globals (dec_clock s) _ C Step)).
Qed.
Lemma record_globals {F} (s t:state 64 F):evaluate(finish_record,s)=(None,t) ->globals t=globals s.
Proof.
intro E;destruct(normal_decl _ _ _ _ _ _ E) as (b & last & _ & Body & ->).
destruct(seq_done _ _ _ _ Body) as (u & A & T);destruct(seq_done _ _ _ _ T) as (v & B & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & D & End);destruct(assignment_state _ _ _ _ End) as (w & _ & ->).
exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ D))(eq_trans(proj2(store_keeps_bindings _ _ _ _ B))(proj2(store_keeps_bindings _ _ _ _ A)))).
Qed.
Lemma keys_arenas {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(keys_bind,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
intros M P O E;destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval s slot_count) as [[[count]| |]|];try discriminate Args;injection Args as <-.
rewrite(proj1 M) in Look.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp val (proj1 M) P O Look Call) as (-> & Room & Ptr & Ok & _).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (w & z & _ & Both & ->).
destruct(seq_done _ _ _ _ Both) as (u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?st)=_=>pose proof(copied_loop_globals st u (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) Loop) as G end.
exists(heap_next hp(count*n2w 32)%w);split;[|split;[exact Ok|lia]].
change(arena_pointers z (heap_next hp(count*n2w 32)%w) fp sp);unfold arena_pointers;rewrite(record_globals _ _ Finish),G;exact Ptr.
Qed.
Lemma outer_arenas {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(access_outer,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
intros M Ptr O E;destruct(normal_prefix_path _ _ _ _ key_row_path _ _ _ _ (reached_root _ s) E) as (k & last & Path & R & Slots & Body).
assert(Low:w2n(n2w 0:word 64)+8<=w2n hp) by (change(8<=w2n hp);pose proof(proj1 O) as H;unfold sourceBase in H;lia).
destruct(checked_protection _ _ _ _ _ (n2w 0) Path key_prefix_frame M _ _ _ Ptr O Low) as (h & Pk & Ok & Grow & _).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(keys_arenas _ _ _ _ _ Mk Pk Ok Body) as (q & Q & Ord & Larger).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (end_ & Run & Mem);rewrite E in Run;injection Run as <-.
exists q;split;[unfold arena_pointers;rewrite(f_equal snd Mem : globals t=globals last);exact Q|split;[exact Ord|lia]].
Qed.

(** Each stored key count can be recovered from the final table.  The region
    occupied by the table must already lie below the allocation cursor. *)
Fixpoint stored_widths (m:word 64->word_lab 64) (p:word 64) (idx:N) (ws:list N):Prop:=
match ws with
| []=>True
| x::xs=>(exists w,m(row_field p(n2w idx))=panSem.Word w /\w2n w=x) /\stored_widths m p(idx+1)xs
end.
Theorem decoded_rows_contents {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n i+list.LENGTH ws<=limit ->limit<=window_budget 16 ->
(forall j,w2n j<limit ->w2n(row_field p j)+8<=w2n hp) ->
stored_widths(memory t)p(w2n i)ws /\
(forall j,w2n j<w2n i ->memory t(row_field p j)=memory s(row_field p j)).
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Cap Region.
- split;[exact Logic.I|reflexivity].
- cbn [list.LENGTH] in Size.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
destruct(IHHistory next fp sp limit (mapped_preserved _ (dec_clock s) _ _ H M) Pu Next At Ord ltac:(lia) Cap ltac:(intros j J;specialize(Region j J);lia)) as (Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ split;[exists w;rewrite n2w_w2n,(Earlier i ltac:(lia));auto|exact Tail].
+ intros j J;rewrite(Earlier j ltac:(lia));exact(access_row_keeps_earlier_count(dec_clock s) _ _ _ _ _ _ _ M Ptr O P I J ltac:(lia) (Region j ltac:(lia)) H).
Qed.

Lemma record_after_base p i off:
w2n p+w2n i*24+24<=dimword 64 ->off<24 ->
w2n(indexed_word p i 24+n2w off)%w=w2n p+w2n i*24+off.
Proof.
intros Room Small;assert(Prod:w2n(i*n2w 24)%w=w2n i*24) by
(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64)) with 24;apply N.mod_small;lia).
assert(Base:w2n(indexed_word p i 24)=w2n p+w2n i*24).
{ unfold indexed_word,word_add;rewrite w2n_n2w,Prod;apply N.mod_small;lia. }
rewrite frame_slot_offset by (rewrite Base;lia);rewrite Base;reflexivity.
Qed.
Theorem decoded_rows_prior_heap {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n i+list.LENGTH ws<=limit ->w2n p+limit*24<=w2n hp ->
forall a,w2n a+8<=w2n p ->memory t a=memory s a.
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Region a Low;[reflexivity|].
cbn [list.LENGTH] in Size;pose proof(w2n_lt hp) as Fit.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
rewrite(IHHistory next fp sp limit (mapped_preserved _ (dec_clock s) _ _ H M) Pu Next At Ord ltac:(lia) ltac:(lia) a Low).
apply(access_row_disjoint_cell (dec_clock s) _ _ _ _ _ _ _ M Ptr O P I);[|lia|exact H].
intros off Off Eq;assert(Small:off<24) by (destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off ltac:(lia) Small) as Addr;rewrite <-Eq in Addr;lia.
Qed.
End Qz376.

Module Qz377.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.
Import Qz36a Qze6 Qz50 Qzd4 Qz17d Qz1c6 Qzf0 Qz67 Qz41 Qz16 Qz1c7.
Import Qz18 Qz365 Qz40 Qz64 Qz1c Qzfc Qz2e9 Qz8f.
Definition au_key:=strlit "au".
Definition tx_slot off:=increment(strlit "tx")(n2w off).
Definition result_store off idx:prog 64:=Store(tx_slot off)(RField idx(Var Local au_key)).
Definition advance_arg:prog 64:=Assign Local(strlit "k")(increment(strlit "k")(n2w 1)).
Definition store_result:=Seq(result_store 272 0)(Seq(result_store 280 1)advance_arg).
Definition read_au:=DecCall au_key (Comb[One;One])(strlit "decode_authorizations")
[RField 0(Var Local(strlit "aul"));RField 1(Var Local(strlit "aul"))] store_result.
Definition list_arm:=DecCall(strlit "aul")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")] read_au.
Definition tag_test:exp 64:=Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 4)).
Definition tagged_arm:=If tag_test list_arm Skip.
Definition mark_list (p:prog 64):=match p with Seq(If _ (DecCall key _ _ _ _) _) _=>bool_decide(key=strlit "aul")|_=>false end.
Definition rlp_decoder:=function_body guestFn_decode_transaction_rlp.
Definition signature_fields:=match prefix_target mark_list [] rlp_decoder with Some(Seq _ q)=>q|_=>Skip end.



Local Opaque evaluate guest_table signature_fields.
End Qz377.

Module Qz378.
Import Base Classical.
Import words.
Import panSem.
Open Scope N_scope.

(** A footprint is a set of Pancake word-cell addresses. The locality field
    states exactly which observations may affect an assertion. *)
Definition word_heap := word 64 -> word_lab 64.
Definition footprint := word 64 -> Prop.
Definition disjoint_cells (a b:footprint) := forall x,a x ->b x ->False.
Record heap_assertion := {
cells : footprint;
holds : word_heap ->Prop;
holds_local : forall m m', (forall a,cells a ->m' a=m a) ->holds m ->holds m'
}.

Definition word_points_to (addr:word 64) (value:word_lab 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=addr;holds:=fun m=>m addr=value|}.
intros m m' Same H;rewrite(Same addr eq_refl);exact H.
Defined.

Definition separating_conjunction (p q:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells p a \/ cells q a;
holds:=fun m=> disjoint_cells(cells p)(cells q) /\holds p m /\holds q m|}.
intros m m' Same (D & P & Q);split;[exact D|split].
- apply(holds_local p m m');[intros a H;apply Same;left;exact H|exact P].
- apply(holds_local q m m');[intros a H;apply Same;right;exact H|exact Q].
Defined.

Definition writes_within (w:footprint) (m m':word_heap):=forall a,~w a ->m' a=m a.
Lemma heap_frame (p:heap_assertion) w m m':
writes_within w m m' ->disjoint_cells(cells p)w ->holds p m ->holds p m'.
Proof. intros W D;apply holds_local;intros a Read;apply W;exact(D a Read). Qed.



Definition above_frontier (base:word 64):footprint:=fun a=>w2n base<w2n a+8.
Definition owned_below (p:heap_assertion)(base:word 64):=forall a,cells p a ->w2n a+8<=w2n base.
Lemma frame_below (p:heap_assertion) base m m':
(forall a,w2n a+8<=w2n base ->m' a=m a) ->owned_below p base ->holds p m ->holds p m'.
Proof.
intros W Below;apply(heap_frame p (above_frontier base) m m');[intros a H;apply W;unfold above_frontier in H;lia|].
intros a H;unfold above_frontier;specialize(Below a H);lia.
Qed.
End Qz378.

Module Qz379.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Definition access_layout {F} (t:state 64 F) (initial fp sp p count:word 64) :=
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n initial<=w2n p<=w2n next /\
forall j,w2n j<w2n count ->w2n p<=w2n(row_field p j) /\w2n(row_field p j)+8<=w2n next.

Lemma decoded_rows_arenas {F} p (s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next.
Proof.
induction 1;intros hp fp sp M Ptr O;[exists hp;split;[exact Ptr|split;[exact O|lia]]|].
destruct(outer_arenas(dec_clock s) u hp fp sp M Ptr O H) as (q & Q & Ok & Grow).
destruct(IHdecoded_rows q fp sp (mapped_preserved _ (dec_clock s) _ _ H M) Q Ok) as (last & End & Good & G).
exists last;split;[assumption|split;[assumption|lia]].
Qed.
Import Qz378.
Theorem decoded_access_frame {F} (s t:state 64 F) ret hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
(forall frame,owned_below frame hp ->holds frame(memory s) ->holds frame(memory t)) /\
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P0 O0 E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[list_count_expr;Const(n2w 24)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq access_loop decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) access_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound access_loop eq_refl _ _ _ Q)).
destruct(seq_return_after access_loop decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(heap_next p(count*n2w 24)%w)) by (split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(decoded_keys_budget entry finish _ _ _ Map P I Hp count Ne (N.le_0_l _) Loop) as (ws & q & Rows & (_ & Cap) & Paid & Length).
assert(Pf:has_word finish(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish list_count_expr=Some(ValWord count)).
{ unfold list_count_expr in *;cbn [eval] in Cnt |- *;rewrite(Qz42.framed_sound (strlit "lst") access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(returned_expression _ _ _ _ Done) as V;cbn [decoder_return eval OPT_MMAP] in V;fold(eval finish list_count_expr) in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
assert(Exact:forall j,w2n j<w2n count ->w2n(row_field p j)=w2n p+w2n j*24+16).
{ intros j J;pose proof(w2n_lt (heap_next p(count*n2w 24)%w)) as Max.
assert(Idx:w2n(j*n2w 24)%w=w2n j*24) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n j*24<dimword 64);lia).
pose proof(frame_slot_offset (j*n2w 24)%w 16 ltac:(rewrite Idx;lia)) as Offset.
unfold row_field,word_add at 1;rewrite w2n_n2w;fold ((j*n2w 24+n2w 16)%w:word 64).
rewrite N.mod_small by (rewrite Offset,Idx;lia);rewrite Offset,Idx;lia. }
assert(Region:forall j,w2n j<w2n count ->w2n(row_field p j)+8<=w2n(heap_next p(count*n2w 24)%w)) by (intros j J;rewrite Exact by assumption;lia).
pose proof(proj1(decoded_rows_contents _ _ _ _ _ Rows _ _ _ _ Map P I Ptr Ok ltac:(rewrite Length;apply N.le_refl) Bnd Region)) as Stored.
destruct(decoded_rows_arenas _ _ _ _ _ Rows _ _ _ Map Ptr Ok) as (last & Final & Ordered & Grow).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
split.
{ intros frame Below;apply(frame_below frame hp);[|exact Below].
intros a Low;change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite(decoded_rows_prior_heap _ _ _ _ _ Rows _ _ _ (w2n count) Map P I Ptr Ok ltac:(rewrite Length;lia) Room a ltac:(lia)).
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia. }
exists p,count,ws;split;[reflexivity|split;[exact Length|split;[change(w2n q<=2952790016) in Cap;lia|split;[change(stored_widths(memory end_)p 0 ws);rewrite(f_equal fst Mem : memory end_=memory finish);exact Stored|]]]].
exists last;split;[change(arena_pointers end_ last fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|].
split;[exact Ordered|split;[lia|intros j J;specialize(Region j J);rewrite(Exact _ J) in *;lia]].
Qed.
Theorem decoded_access_layout {F} (s t:state 64 F) ret hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
exists p count ws,ret=panSem.RStruct[ValWord p;ValWord count] /\
list.LENGTH ws=w2n count /\ slots ws<=92274688 /\ stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof. intros M P O E;exact(proj2(decoded_access_frame _ _ _ _ _ _ M P O E)). Qed.
End Qz379.

Module Qz37a.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.
Import Qz36a Qze6 Qz50 Qzd4 Qz17d Qz1c6 Qzf0 Qz67 Qz41 Qz16 Qz1c7.
Import Qz18 Qz365 Qz40 Qz64 Qz1c Qzfc Qz2e9 Qz8f.
Import Qz55 Qz56.
Import Qz373.
Local Lemma bswap_reader {F}: @read_env F (grant (strlit "bswap64") no_reads).
Proof.
apply grant_sound;[apply no_reads_sound|].
eapply (read_only_entry no_reads _ [(strlit "x",One)] (function_body guestFn_bswap64) One);
[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
Qed.
Lemma u256_from_be_reader {F}: @preserves_call F (strlit "u256_from_be").
Proof.
eapply (read_only_entry (grant (strlit "bswap64") no_reads) _ [(strlit "p",One);(strlit "n",One)]
(function_body guestFn_u256_from_be) (Comb[One;One;One;One]));
[vm_compute;reflexivity|apply bswap_reader|vm_compute;reflexivity].
Qed.
Lemma tail_reader {F} (s t:state 64 F) fn es ret:
@preserves_call F fn -> code s=guest_table ->
evaluate(panLang.Call None fn es,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Pure C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|] u] eqn:Call;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as _ <-.
rewrite C in L;exact(Pure _ _ _ _ L (set_locals ls(dec_clock s)) u _ C Call).
Qed.
Theorem signature_scalar_preserves {F} (s t:state 64 F) out:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_u256,s)=(Some(panSem.Return out),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_item,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Tail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st) in * end.
pose proof(tail_reader start u _ _ _ u256_from_be_reader (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as Finish.
exact(eq_trans Finish (scalar_decoder_preserves (set_locals ls(dec_clock s)) z _ C Call)).
Qed.
End Qz37a.

Module Qz37b.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz1c5 Qz2.
Import Qz36a Qze6 Qz50 Qzd4 Qz17d Qz1c6 Qzf0 Qz67 Qz41 Qz16 Qz1c7.
Import Qz18 Qz365 Qz40 Qz64 Qz1c Qzfc Qz2e9 Qz8f.
Import Qz55 Qz56.
Import Qz373.
Import Qz37a Qz377 Qz17a Qz68.
Definition signature_call es:prog 64:=Call(Some(Some(Local,strlit "v"),None))(strlit "tx_scalar_u256")es.
Definition signature_write off:prog 64:=Store(tx_slot off)(Var Local(strlit "v")).
Lemma signature_value {F} es (s t:state 64 F) tx:
code s=guest_table ->has_word s(strlit "tx") tx ->evaluate(signature_call es,s)=(None,t) ->
has_word t(strlit "tx") tx /\ memory_globals t=memory_globals s /\
exists v,eval t (Var Local(strlit "v"))=Some v /\ list.LENGTH(flatten v)=4.
Proof.
intros C Tx E;unfold signature_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run;try destruct r;try discriminate E.
destruct(bool_decide(shape_of v=sh)) eqn:Sh;cbn in E;[|discriminate E].
destruct(is_valid_value _ _ _ _) eqn:Valid;[|discriminate E];injection E as <-.
assert(D:FLOOKUP guest_table(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_u256,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply bool_decide_spec in Sh.
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx|].
split;[exact(signature_scalar_preserves (set_locals ls(dec_clock s)) u v C Run)|].
exists v;split;[cbn [eval set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite length_flatten_eq_size_of_shape,Sh;[reflexivity|rewrite Sh;reflexivity].
Qed.
Lemma outside_words_miss tx off ws cell:
(forall d,off<=d<off+8*list.LENGTH ws ->cell<>(tx+n2w d)%w) ->
misses_words cell (tx+n2w off)%w ws.
Proof.
revert off;induction ws as [|w ws IH];intros off Outside;cbn [misses_words];[exact Logic.I|].
cbn [list.LENGTH] in Outside;split.
- first [apply Outside;lia|intro Eq;apply(Outside off ltac:(lia));symmetry;exact Eq].
- change(misses_words cell ((tx+n2w off)+n2w 8)%w ws).
rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply IH;intros;apply Outside;lia.
Qed.
Lemma signature_row {F} es off tail (s t:state 64 F) tx ret cell:
(forall d,off<=d<off+32 ->cell<>(tx+n2w d)%w) ->code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(Seq(signature_call es)(Seq(signature_write off)tail),s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\has_word u(strlit "tx")tx /\memory u cell=memory s cell /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Outside C Tx E;destruct(returning_sequence (signature_call es) _ _ _ _ eq_refl E) as (a & Call & Rest).
destruct(returning_sequence (signature_write off) _ _ _ _ eq_refl Rest) as (u & Put & Tail).
destruct(signature_value _ _ _ _ C Tx Call) as (Ta & MG & val & V & Len).
exists u;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Call);exact C|].
split;[unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") (signature_write off) eq_refl _ _ _ Put Logic.I);exact Ta|].
split;[|exact Tail].
unfold signature_write,tx_slot in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put;rewrite(increment_eval _ _ _ _ Ta),V in Put.
cbn [ValWord] in Put;destruct(mem_stores (tx+n2w off)%w (flatten val) (memaddrs a) (memory a)) as [m|] eqn:Write;[injection Put as <-|discriminate Put].
unfold gas_cell;cbn [set_memory memory];rewrite(misses_words_sound _ _ _ _ _ _ (outside_words_miss tx off (flatten val) cell ltac:(rewrite Len;exact Outside)) Write).
exact(f_equal (fun mg=>fst mg cell) MG).
Qed.
Definition signature_index i :exp 64:=match i with
|0=>Var Local(strlit "k")|_=>increment (strlit "k")(n2w i) end.
Definition signature_entry i off tail:=Seq(signature_call [Var Local(strlit "arr");signature_index i;Const(n2w 32)])
(Seq(signature_write off)tail).
Theorem signature_record_outside {F} (s t:state 64 F) tx ret cell:
(forall d,288<=d<384 ->cell<>(tx+n2w d)%w) ->
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ memory t cell=memory s cell.
Proof.
intros Outside C Tx E.
change(evaluate(signature_entry 0 288(signature_entry 1 320(signature_entry 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t)) in E.
unfold signature_entry in E.
repeat lazymatch goal with
| H:evaluate(Seq(signature_call ?args)(Seq(signature_write ?off)?p),?u)=_ |- _ =>
let z:=fresh "next" in let Cz:=fresh "Code" in let Tz:=fresh "Tx" in let G:=fresh "Cell" in let R:=fresh "Tail" in
destruct(signature_row args off p u t tx ret cell ltac:(intros;apply Outside;lia)
ltac:(assumption) ltac:(assumption) H) as (z & Cz & Tz & G & R);clear H
end.
lazymatch goal with H:evaluate(panLang.Return _,?u)=_ , Tx':has_word ?u _ tx |- _=>
rewrite evaluate_eqn in H;cbn [evaluate_body eval] in H;rewrite Tx' in H;injection H as <- <- end.
split;[reflexivity|cbn [empty_locals set_locals memory];congruence].
Qed.
Theorem signature_record {F} (s t:state 64 F) tx ret:
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\ gas_cell t tx 280=gas_cell s tx 280.
Proof.
intros C Tx E;apply(signature_record_outside _ _ _ _ (tx+n2w 280)%w);try assumption.
intros d Range Eq;apply(proj1(offset_equal tx 280 d ltac:(vm_compute;reflexivity) ltac:(change(d<18446744073709551616);lia))) in Eq;lia.
Qed.
Import Qz320.
End Qz37b.

Module Qz37c.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Definition acc_slot off idx:prog 64:=Store(tx_slot off)(RField idx(Var Local(strlit "acc"))).
Definition install_access:=Seq(acc_slot 208 0)(Seq(acc_slot 216 1)advance_arg).
Definition access_binding:=DecCall(strlit "acc")(Comb[One;One])(strlit "decode_access_list")
[RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))] install_access.
Definition access_list_arm:=DecCall(strlit "al")(Comb[One;One])(strlit "tx_list_item")
[Var Local(strlit "arr");Var Local(strlit "k")] access_binding.
Definition optional_access:=If(Cmp asm.NotEqual(Var Local(strlit "t"))(Const(n2w 0)))access_list_arm Skip.
Definition mark_access (pr:prog 64):=match pr with Seq(If _ (DecCall k _ _ _ _) _) _=>bool_decide(k=strlit "al")|_=>false end.
Definition after_access:=match prefix_target mark_access [] rlp_decoder with Some(Seq _ q)=>q|_=>Skip end.



Lemma transport_widths m m' p idx ws:
stored_widths m p idx ws ->
(forall j,idx<=j<idx+list.LENGTH ws ->m'(row_field p(n2w j))=m(row_field p(n2w j))) ->
stored_widths m' p idx ws.
Proof.
revert idx;induction ws as [|x xs IH];intros idx S Cells;[exact Logic.I|].
destruct S as ((w & W & Q) & Tail);cbn [list.LENGTH] in Cells;split.
- exists w;rewrite Cells by lia;auto.
- apply IH;[exact Tail|intros;apply Cells;lia].
Qed.

Lemma install_access_result {F} (s t:state 64 F) tx p count:
has_word s(strlit "tx")tx ->
FLOOKUP(locals s)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(install_access,s)=(None,t) ->
gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 208)%w ->a<>(tx+n2w 216)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(Var Local(strlit "acc")))=Some(ValWord p)) by (cbn [eval];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(Var Local(strlit "acc")))=Some(ValWord count)) by (cbn [eval];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & Ap & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & Bn & Bf).
assert(Ne:(tx+n2w 208)%w<>(tx+n2w 216)%w) by (intro Eq;apply(proj1(offset_equal tx 208 216 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.

Theorem access_binding_table {F} (s t:state 64 F) hp fp sp tx:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
exists p count ws,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws /\access_layout t hp fp sp p count.
Proof.
intros M P O Tx Before E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(decoded_access_layout (set_locals ls(dec_clock s)) mid _ hp fp sp M P O Call) as (p & n & ws & -> & Len & Size & Stored & next & Ptr & Ord & Start & Region).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result _ _ _ _ _ Tb Pair Body) as (Base & Count & G & Clean).
exists p,n,ws;split;[exact Base|split;[exact Count|split;[exact Len|split;[exact Size|split]]]].
- change(stored_widths(memory last)p 0 ws);apply(transport_widths(memory mid));[exact Stored|].
intros j J;assert(Jn:j<w2n n) by lia;assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;exact Jn)) as [Low _].
apply Clean;intro Eq;rewrite Eq in Low;rewrite frame_slot_offset in Low by (pose proof(w2n_lt hp);lia);lia.
- exists next;split;[change(arena_pointers last next fp sp);unfold arena_pointers;rewrite G;exact Ptr|auto].
Qed.

Definition installed_table {F} (s:state 64 F) (tx hp fp sp:word 64):=
exists p count ws,gas_cell s tx 208=panSem.Word p /\gas_cell s tx 216=panSem.Word count /\
list.LENGTH ws=w2n count /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\access_layout s hp fp sp p count.







Theorem signed_access_table {F} (s t:state 64 F) tx hp fp sp ret:
code s=guest_table ->has_word s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
installed_table s tx hp fp sp ->evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tx /\gas_cell t tx 280=gas_cell s tx 280 /\
exists p n ws,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory t)p 0 ws.
Proof.
intros C Tx Before (p & n & ws & Base & Count & Len & Size & Stored & next & Ptr & Ord & Start & Region) End.
destruct(signature_record _ _ _ _ C Tx End) as (-> & Auth);split;[reflexivity|split;[exact Auth|]].
assert(Field:forall k,k<288 ->gas_cell t tx k=gas_cell s tx k).
{ intros k K;eapply(proj2(signature_record_outside _ _ _ _ (tx+n2w k)%w _ C Tx End)).
Unshelve. intros d D Eq;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia))) in Eq;lia. }
exists p,n,ws;split;[rewrite Field by lia;exact Base|split;[rewrite Field by lia;exact Count|split;[exact Len|split;[exact Size|]]]].
apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Low & High).
eapply(proj2(signature_record_outside _ _ _ _ _ _ C Tx End)).
Unshelve. intros d D Eq;rewrite Eq in Low;rewrite frame_slot_offset in Low by (pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz37c.

Module Qz37d.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37a Qz74 Qz1fe Qzc3.
Definition auth_fields:=match prefix_target (decl_name "a") [] (list_decoder_body guestFn_decode_authorizations) with
|Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition auth_base_key:=strlit "a".
Definition field_reader (f:mlstring):=bool_decide(f=strlit "tx_scalar_u256" \/f=strlit "tx_scalar_word" \/f=strlit "tx_fixed_bytes").
Definition write_offset (e:exp 64):option N:=match e with
|Op asm.Add [Var Local key;Const off]=>if decide(key=auth_base_key) then Some(w2n off) else None
|_=>None end.
Fixpoint writes_record (p:prog 64):bool:=match p with
|Seq l r=>Qz42.framed auth_base_key l && writes_record l && writes_record r
|DecCall k _ f _ q=>bool_decide(k<>auth_base_key) && field_reader f && writes_record q
|Call (Some(Some(Local,_),None)) f _=>field_reader f
|Store dst _=>match write_offset dst with Some k=>k <? 120|None=>false end
|Assign Local _ _=>true|_=>false end.
Example checked_auth_fields:writes_record auth_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scalar_word_preserves {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_tx_scalar_word,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_item")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_item,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(read_only_sound _ (@no_reads_sound F) q eq_refl st u _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Tail end.
exact(eq_trans Tail (scalar_decoder_preserves (set_locals ls(dec_clock s)) z _ C Call)).
Qed.
Lemma field_reader_frame {F} f (vs:list(panSem.v 64)) pc ls sh (s t:state 64 F) ret:
field_reader f=true ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
evaluate(pc,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Read L C E;unfold field_reader in Read;apply bool_decide_spec in Read;destruct Read as [->|[->| ->]].
all:rewrite <-C in L.
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_u256")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)],(function_body guestFn_tx_scalar_u256,Comb[One;One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(signature_scalar_preserves s t ret C E).
- assert(Fn:FLOOKUP guest_table(strlit "tx_scalar_word")=Some([(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)],(function_body guestFn_tx_scalar_word,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->;exact(scalar_word_preserves s t ret C E).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ C fixed_bytes_lookup L) as ->;exact(fixed_bytes_frame s t ret C E).
Qed.

Lemma write_offset_value {F} (s:state 64 F) e off base:
write_offset e=Some off ->has_word s auth_base_key base ->eval s e=Some(ValWord(base+n2w off)%w).
Proof.
intro E;unfold write_offset in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end.
injection E as <-;subst;rewrite n2w_w2n;apply increment_eval.
Qed.

Definition below_record {F} (s t:state 64 F) (base:word 64):=globals t=globals s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Lemma data_below_record {F} (s t:state 64 F) (base:word 64):
memory_globals t=memory_globals s ->below_record s t base.
Proof. intros H;unfold memory_globals in H;injection H as G M;split;[congruence|intros;congruence]. Qed.
Lemma below_trans {F} (s u t:state 64 F) (base:word 64):
below_record s u base ->below_record u t base ->below_record s t base.
Proof. intros (Gu & Mu) (Gt & Mt);split;[congruence|intros a A;rewrite Mt,Mu by assumption;reflexivity]. Qed.
Theorem checked_writes_record {F} pr:writes_record pr=true ->forall (s t:state 64 F) base,
mapped s ->has_word s auth_base_key base ->w2n base+120<=dimword 64 ->
evaluate(pr,s)=(None,t) ->below_record s t base.
Proof.
induction pr;cbn [writes_record];intros Check s0 t base M A Room Run;try discriminate Check.
- destruct v;try discriminate Check;destruct(assignment_state _ _ _ _ Run) as (x & _ & ->);apply data_below_record;reflexivity.
- destruct(write_offset e) as [off|] eqn:Of;[|discriminate Check];apply N.ltb_lt in Check.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|eapply store_above;[exact M|eapply write_offset_value;eassumption|rewrite frame_slot_offset by lia;lia|exact Run]].
- apply Bool.andb_true_iff in Check as (Both & R);apply Bool.andb_true_iff in Both as (Frame & L).
destruct(seq_done _ _ _ _ Run) as (u & E & End);apply(below_trans _ u _ _).
+ exact(IHpr1 L _ _ _ M A Room E).
+ apply(IHpr2 R _ _ _ (mapped_preserved _ _ _ _ E M));[unfold has_word;rewrite(Qz42.framed_sound _ _ Frame _ _ _ E Logic.I);exact A|exact Room|exact End].
- destruct o as [[[[kind dst]|] [handler|]]|];try discriminate Check;destruct kind;try discriminate Check.
destruct(assignment_call _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & _ & L & Call & ->).
rewrite(proj1 M) in L;apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Check L (proj1 M) Call).
- apply Bool.andb_true_iff in Check as (Both & Rest);apply Bool.andb_true_iff in Both as (Ne & Read);apply bool_decide_spec in Ne.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s0)) _ _ Call M).
assert(Ab:has_word bound auth_base_key base) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact A).
apply(below_trans s0 bound last base);[apply data_below_record;exact(field_reader_frame _ _ _ _ _ (set_locals ls(dec_clock s0)) _ _ Read L (proj1 M) Call)|exact(IHpr Rest _ _ _ Mb Ab Room Body)].
Qed.

Definition auth_row:=list_decoder_body guestFn_decode_authorizations.
Definition bind_row:=Dec auth_base_key One (indexed_address(strlit "recs")(strlit "i")120) auth_fields.
Example auth_row_path:prefix_target(decl_name "a")[strlit "recs";strlit "i"] auth_row=Some bind_row.
Proof. reflexivity. Qed.
Example auth_row_prefix:prefix_protects(decl_name "a")auth_row=true.
Proof. reflexivity. Qed.
Import Qz370.
Theorem auth_row_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->w2n i<n ->
w2n p+120*n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
intros M P I Lt Fit Low Run hp fp sp Ptr O Below.
destruct(normal_prefix_path _ _ _ _ auth_row_path _ _ _ _ (reached_root _ s) Run) as (k & last & Path & R & Slots & Body).
destruct(checked_protection _ _ _ _ _ _ Path auth_row_prefix M _ _ _ Ptr O Below) as (q & Q & Ok & Grow & Mem).
assert(Mk:mapped k) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Pk:has_word k(strlit "recs")p) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact P).
assert(Ik:has_word k(strlit "i")i) by (unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact I).
pose proof(indexed_eval k _ _ p i 120 Pk Ik) as Value.
destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & V & Fields & End);rewrite Value in V;injection V as <-.
set(base:=indexed_word p i 120).
assert(Addr:w2n base=w2n p+w2n i*120).
{ assert(Mul:w2n(i*n2w 120)%w=w2n i*120) by (unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n i*120<dimword 64);lia).
unfold base,indexed_word,word_add;rewrite w2n_n2w,Mul,N.mod_small by lia;reflexivity. }
assert(A:has_word(set_var auth_base_key(ValWord base)k)auth_base_key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_writes_record _ checked_auth_fields (set_var auth_base_key(ValWord base)k) u base Mk A ltac:(rewrite Addr;lia) Fields) as (G & Kept).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as (z & E & Exit);rewrite Run in E;injection E as <-;subst last.
assert(Gt:globals t=globals u) by exact(f_equal snd Exit).
exists q;split;[unfold arena_pointers;rewrite Gt,G;exact Q|split;[exact Ok|split;[exact Grow|]]].
exact(eq_trans(f_equal(fun mg=>fst mg cell)Exit)(eq_trans(Kept cell ltac:(rewrite Addr;lia))Mem)).
Qed.

Lemma auth_loop_preserves {F} (s t:state 64 F) p i n cell:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
eval s list_count_expr=Some(ValWord n) ->w2n p+120*w2n n<=dimword 64 ->w2n cell+8<=w2n p ->
evaluate(While list_guard auth_row,s)=(None,t) ->protected_transition s t cell.
Proof.
remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> M P I Count Fit Low Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(G:eval s list_guard=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by (unfold list_guard;cbn [eval];rewrite I;fold(eval s list_count_expr);rewrite Count;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in Run;destruct(N.ltb_spec(w2n i)(w2n n)) as [Lt|Ge].
2:{ injection Run as <-;intros hp fp sp Ptr O B;exists hp;split;[exact Ptr|split;[exact O|split;reflexivity]]. }
cbn [ValWord] in Run;destruct(clock s=?0) eqn:Zero;[discriminate Run|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in Run.
destruct(evaluate(auth_row,dec_clock s)) as [[res|] u] eqn:Row.
{ pose proof(ordinary_or_raise_sound auth_row eq_refl _ _ _ Row) as Flow;destruct res;contradiction || discriminate Run. }
pose proof(evaluate_clock _ _ _ _ Row) as Used;cbn [dec_clock set_clock clock] in Used.
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "recs") auth_row eq_refl _ _ _ Row Logic.I);exact P).
pose proof(nested_stride_sound (strlit "i") auth_row 1 eq_refl (dec_clock s) i I) as Inc;rewrite Row in Inc.
assert(Cu:eval u list_count_expr=Some(ValWord n)) by (unfold list_count_expr in *;cbn [eval] in Count |- *;rewrite(Qz42.framed_sound(strlit "lst") auth_row eq_refl _ _ _ Row Logic.I);exact Count).
eapply(transitive_protection s u t);[exact(auth_row_preserves(dec_clock s) _ _ _ _ _ M P I Lt Fit Low Row)|].
exact(IH(clock u) ltac:(lia) u t _ eq_refl (mapped_preserved _ (dec_clock s) _ _ Row M) Pu Inc Cu Fit Low Run).
Qed.

Theorem decoded_authorizations_protect {F} (s t:state 64 F) ret cell:
mapped s ->evaluate(function_body guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->
protected_transition s t cell.
Proof.
intros M E hp fp sp P0 O0 Low;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(bounded_slices_frame (set_locals ls(dec_clock s)) mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & Prefix) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[list_count_expr;Const(n2w 120)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq (While list_guard auth_row) decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) (While list_guard auth_row)) by (intros st fin val Q;exact(ordinary_or_raise_sound (While list_guard auth_row) eq_refl _ _ _ Q)).
destruct(seq_return_after (While list_guard auth_row) decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Size:w2n(count*n2w 120)%w=w2n count*120).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*120<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room;pose proof(w2n_lt(heap_next p(count*n2w 120)%w)) as Max.
destruct(auth_loop_preserves entry finish p (n2w 0) count cell Map P I Ne ltac:(lia) ltac:(lia) Loop _ _ _ Ptr Ok ltac:(lia)) as (next & Final & Ordered & Grow & Safe).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists next;split;[change(arena_pointers end_ next fp sp);unfold arena_pointers;rewrite(f_equal snd Mem : globals end_=globals finish);exact Final|split;[exact Ordered|split;[lia|]]].
change(memory end_ cell=memory s cell);rewrite(f_equal fst Mem : memory end_=memory finish),Safe;change(memory allocated cell=memory s cell).
rewrite AllocMem;apply Prefix;lia.
Qed.
End Qz37d.

Module Qz37e.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Lemma install_authorization_result {F} (s t:state 64 F) tx p count:
has_word s(strlit "tx")tx ->
FLOOKUP(locals s)(au_key)=Some(panSem.RStruct[ValWord p;ValWord count]) ->
evaluate(store_result,s)=(None,t) ->
gas_cell t tx 272=panSem.Word p /\gas_cell t tx 280=panSem.Word count /\
globals t=globals s /\forall a,a<>(tx+n2w 272)%w ->a<>(tx+n2w 280)%w ->memory t a=memory s a.
Proof.
intros Tx Pair E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & End).
destruct(assignment_state _ _ _ _ End) as (x & _ & ->).
destruct(store_keeps_bindings _ _ _ _ A) as (Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B) as (_ & Gv).
assert(V:eval s (RField 0(Var Local(au_key)))=Some(ValWord p)) by (cbn [eval];rewrite Pair;reflexivity).
assert(Tu:has_word u(strlit "tx")tx) by (unfold has_word;rewrite Lu;exact Tx).
assert(W:eval u (RField 1(Var Local(au_key)))=Some(ValWord count)) by (cbn [eval];rewrite Lu,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tx) V A) as (_ & Ap & Af).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Tu) W B) as (_ & Bn & Bf).
assert(Ne:(tx+n2w 272)%w<>(tx+n2w 280)%w) by (intro Eq;apply(proj1(offset_equal tx 272 280 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
split;[exact(eq_trans(Bf _ Ne)Ap)|split;[exact Bn|split;[exact(eq_trans Gv Gu)|intros a X Y;exact(eq_trans(Bf a Y)(Af a X))]]].
Qed.


Theorem authorizations_preserve_cell {F} (s t:state 64 F) cell tx:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->evaluate(tagged_arm,s)=(None,t) ->
protected_transition s t cell.
Proof.
intros M Tx Tag N1 N2 E;unfold tagged_arm in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s tag_test=Some(ValWord(n2w 1))) by (unfold tag_test;cbn [eval];rewrite Tag;reflexivity).
rewrite G in E;change(evaluate(list_arm,s)=(None,t)) in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(au:=st) in * end.
assert(Ma:mapped au) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
rewrite(proj1 M) in L;pose proof(protected_callee (strlit "tx_list_item") _ _ _ _ (set_locals ls(dec_clock s)) mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto) L M Call) as Prefix.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (args & b & ls' & rt & pair & z & u & Args & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_authorizations,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ma) Fn Look) as ->.
lazymatch type of Decode with evaluate(_,?child)=_=>pose proof(decoded_authorizations_protect child z pair cell Ma Decode) as Protect;
idtac end.
assert(Shape:shape_of pair=Comb[One;One]).
{ pose proof Body as Check;unfold read_au in Check;rewrite evaluate_eqn in Check;cbn [evaluate_body] in Check;rewrite Args,Look in Check;destruct(clock au=?0);[discriminate|];rewrite fix_clock_evaluate,Decode in Check.
destruct(_ && _)%bool eqn:Sh in Check;[|discriminate];apply Bool.andb_true_iff in Sh as (Sh & _);apply bool_decide_spec in Sh;exact Sh. }
destruct(shaped_pair _ Shape) as (p & n & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "tx")tx) by (unfold bound,au,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)au_key=Some(panSem.RStruct[ValWord p;ValWord n])) by (unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_authorization_result _ _ _ _ _ Tb Pair Writes) as (_ & _ & Gt & Keep).
intros hp fp sp Ptr O Low;destruct(Prefix _ _ _ Ptr O Low) as (q & Q & Ok & Grow & Clean).
destruct(Protect _ _ _ Q Ok ltac:(lia)) as (r & Rp & Ord & Grow' & Clean').
exists r;split;[change(arena_pointers u r fp sp);unfold arena_pointers;rewrite Gt;exact Rp|split;[exact Ord|split;[lia|]]].
exact(eq_trans(Keep _ N1 N2)(eq_trans Clean' Clean)).
Qed.

Theorem authorized_table {F} (s t:state 64 F) tx hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "t")(n2w 4) ->
w2n tx+400<=w2n hp ->installed_table s tx hp fp sp ->evaluate(tagged_arm,s)=(None,t) ->
installed_table t tx hp fp sp.
Proof.
intros M Tx Tag Before (p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region) E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->cell<>(tx+n2w 272)%w ->cell<>(tx+n2w 280)%w ->
exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros;apply(authorizations_preserve_cell s t cell tx M Tx Tag);assumption. }
assert(Field:forall k,k<272 ->exists q,arena_pointers t q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\gas_cell t tx k=gas_cell s tx k).
{ intros k K;apply Preserve.
- rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
- intro Eq;apply(proj1(offset_equal tx k 272 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia.
- intro Eq;apply(proj1(offset_equal tx k 280 ltac:(change(k<18446744073709551616);lia) ltac:(vm_compute;reflexivity))) in Eq;lia. }
destruct(Field 208 ltac:(lia)) as (q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia)) as (_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(transport_widths(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j) ltac:(rewrite Id;lia)) as (Lo & Hi).
assert(Ne:forall k,k<=280 ->row_field p(n2w j)<>(tx+n2w k)%w) by (intros k K Eq;rewrite Eq in Lo;rewrite frame_slot_offset in Lo by (pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi (Ne 272 ltac:(lia))(Ne 280 ltac:(lia))) as (_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.



Definition blob_arm:=match after_access with Seq a _=>a|_=>Skip end.
Example following_access:after_access=Seq blob_arm (Seq tagged_arm signature_fields).
Proof. reflexivity. Qed.




Lemma signature_globals {F} (s t:state 64 F) tx ret:
code s=guest_table ->has_word s(strlit "tx")tx ->
evaluate(signature_fields,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C Tx E;change(evaluate(signature_entry 0 288(signature_entry 1 320(signature_entry 2 352
(panLang.Return(Var Local(strlit "tx"))))),s)=(Some(panSem.Return ret),t)) in E.
unfold signature_entry in E.
repeat lazymatch type of E with evaluate(Seq(signature_call ?es)(Seq(signature_write ?off)?tail),?st)=_ =>
let a:=fresh in let b:=fresh in let A:=fresh in let B:=fresh in let K:=fresh in let X:=fresh in
let M:=fresh in let N:=fresh in let Tb:=fresh in let Cb:=fresh in
destruct(returning_sequence(signature_call es)_ _ _ _ eq_refl E) as (a & A & K);
clear E;destruct(returning_sequence(signature_write off)_ _ _ _ eq_refl K) as (b & B & E);
destruct(signature_value es st a tx ltac:(assumption) ltac:(assumption) A) as (X & M & _);
pose proof(eq_trans(proj2(store_keeps_bindings _ _ _ _ B))(f_equal snd M):globals b=globals st) as N;
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz42.framed_sound (strlit "tx")(signature_write off)eq_refl _ _ _ B Logic.I);exact X);
assert(Cb:code b=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);assumption)
end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _) in E;[|discriminate E];destruct(_ <=? _) in E;[injection E as _ <-|discriminate E].
cbn [empty_locals set_locals globals];congruence.
Qed.
Definition table_heap_location {F} (s:state 64 F) (tx p n:word 64):=
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
forall j,w2n j<w2n n ->w2n(row_field p j)+8<=w2n hp.



















Lemma table_field_read {F} (s:state 64 F) tx off w:
has_word s(strlit "tx")tx ->eval s(tx_field off)=Some(ValWord w) ->gas_cell s tx off=panSem.Word w.
Proof. intros Tx E;exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Tx) E). Qed.
End Qz37e.

Module Qz37f.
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
Import Qz19d.
Import Qze0 Qzfc Qz81.
Lemma caller_path_arenas {F} allow mark target (u:state 64 F) p s :
@arena_env F allow -> caller_path mark target u p s ->
arena_check allow (before_mark mark p)=true -> mapped s -> guest_arenas s -> guest_arenas u.
Proof.
intros Env Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off Run P IH|
k sh f args q s pc ls rt v mid Off Enter Run Sh Rt P IH];intros Check M A;[exact A| | |].
all:cbn [before_mark] in Check;rewrite Off in Check;cbn [arena_check] in Check.
- exact (IH Check M A).
- apply Bool.andb_true_iff in Check as [Left Right].
exact (IH Right (mapped_preserved _ _ _ _ Run M) (arena_check_sound _ Env _ Left s mid None M A Run I)).
- apply Bool.andb_true_iff in Check as [Call Tail];destruct Enter as (vs & Args & Lookup & Clock).
rewrite (proj1 M) in Lookup.
apply (IH Tail);[exact (mapped_preserved _ _ _ _ Run (M:mapped(set_locals ls (dec_clock s))))|].
exact (Env _ Call _ _ _ _ Lookup (dec_clock s) mid v M A Run).
Qed.
End Qz37f.
