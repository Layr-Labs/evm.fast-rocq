From Candidate Require Import ProofBatch0004 ProofBatch0005 ProofBatch0000 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0029 ProofBatch0016 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0018 ProofBatch0009 ProofBatch0030 ProofBatch0001 ProofBatch0011 ProofBatch0022 ProofBatch0025 ProofBatch0015 ProofBatch0019 ProofBatch0024 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz3e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Definition begin_stores:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition branch_begin_effect {F} (s t:state 64 F) fr:=
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) /\forall a,
a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Lemma frame_zero_stores {F} (s t:state 64 F) fr ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")(n2w 0) ->
has_word s(strlit "clen")(n2w 0) ->has_word s payload_key(n2w 0) ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->branch_begin_effect s t fr.
Proof.
intros Fr Buf Len Pay E.
destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & C & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
assert(Lu:locals u=locals s) by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl s u None A I) end).
assert(Lv:locals v=locals s) by(lazymatch type of B with evaluate(?p,_)=_=>rewrite <-Lu;apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl u v None B I) end).
assert(Fu:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(Fv:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact Fr).
assert(L:has_word u(strlit "clen")(n2w 0)) by(unfold has_word;rewrite Lu;exact Len).
assert(P:has_word v payload_key(n2w 0)) by(unfold has_word;rewrite Lv;exact Pay).
destruct(stored_word s u _ (Var Local(strlit "cbuf")) _ (n2w 0) (increment_eval s _ fr (n2w 24) Fr) Buf A) as (_ & _ & OtherA).
destruct(stored_word u v _ (Var Local(strlit "clen")) _ (n2w 0) (increment_eval u _ fr (n2w 32) Fu) L B) as (_ & _ & OtherB).
destruct(stored_word v z _ (Var Local(strlit "payload")) _ (n2w 0) (increment_eval v _ fr (n2w 40) Fv) P C) as (_ & Cell & OtherC).
split;[exact Cell|intros a D1 D2 D3;change(memory z a=memory s a);rewrite OtherC,OtherB,OtherA by assumption;reflexivity].
Qed.

Definition begin_tag:=panLang.Load One(increment(strlit "node")(n2w 0)):exp 64.
Theorem initialize_branch_frame {F} (s t:state 64 F) fr ret:has_word s(strlit "fr")fr ->
eval s begin_tag=Some(ValWord(n2w 3)) ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
branch_begin_effect s t fr.
Proof.
intros Fr Tag E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
change(eval s begin_tag=Some tag) in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry(strlit "k")(n2w 3)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run.
cbn [evaluate_body eval] in Run;rewrite K in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run ||
(change(evaluate(panLang.Skip,entry)) with (None,entry) in Run;change(evaluate(begin_stores,entry)=(Some(panSem.Return ret),last)) in Run).
change(branch_begin_effect entry last fr);eapply frame_zero_stores;[| | | |exact Run];
unfold entry,payload_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr || reflexivity.
Qed.
End Qz3e0.

Module Qz3e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Definition value_size_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 168)).
Definition value_ptr_expr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 160)).
Definition value_add:=DecCall(strlit "vl2")One(strlit "rlp_value_encoded_len")[value_ptr_expr;value_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl2")])).
Definition branch_sizes:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq child_size_loop value_add).




Definition scan_readers:=map strlit ["node_ref_len";"mpt_fail"].
Lemma scan_keeps_data {F}:@preserves_data F child_size_loop.
Proof. apply(length_reader_sound (reader_env scan_readers) (checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));
vm_compute;reflexivity. Qed.
End Qz3e1.

Module Qz3e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.








Definition fill_bytes:exp 64:=Op asm.Add [Var Local(strlit "hl");Var Local(strlit "payload")].
Definition buffer_tail:=match function_body guestFn__node_rlp_finish with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))))))=>p|_=>Skip end.
Definition fill_buffer:=DecCall(strlit "buf")One(strlit "alloc")[fill_bytes]buffer_tail.
End Qz3e2.

Module Qz3e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Definition extension_size_expr:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition extension_sizes:=DecCall(strlit "rl")One(strlit "node_ref_len")[extension_size_expr]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "rl")])).
Definition when_tag tag (p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qz3e3.

Module Qz3e4.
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
Import Qzd4 Qz343 Qzc7 Qzf0 Qz171 Qz2c1 Qz99 Qz8e Qz75.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma counted_compact_output {F} (s t:state 64 F) start:
has_word s(strlit "o")start ->evaluate(While compact_guard compact_step,s)=(None,t) ->
exists last,has_word t(strlit "o")last /\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t start Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s compact_guard) as [[[w]| | ]|];try discriminate E.
destruct(negb _) eqn:A;[|injection E as <-;exists start;split;[exact O|lia]].
destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(compact_step,dec_clock s)) as [[r|] mid] eqn:Step.
{ pose proof(byte_assign_exit compact_step eq_refl _ _ _ Step);destruct r;contradiction || discriminate E. }
pose proof(counter_effect_sound (strlit "o") compact_step 1 eq_refl (dec_clock s) start O) as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
destruct(IH (clock mid) ltac:(lia) mid t _ eq_refl Next E) as (last & At & End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1) by(change((w2n start+1) mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem compact_encoded_length {F} (s t:state 64 F) ret:mapped s ->
evaluate(compact_body,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E) as (flag & u & _ & R1 & _).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (i & v & _ & R2 & _).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F) val,evaluate(p,a)<>(Some(panSem.Return val),b)) end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn [evaluate_body] in Early.
destruct(eval a _) as [[[w]| | ]|];try discriminate Early;destruct(negb _) in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(byte_assign_exit p eq_refl _ _ _ Early) end. }
destruct(seq_return_after _ _ _ _ _ NoEarly R2) as (before & Setup & Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (o & z & [= <-] & R3 & _).
destruct(seq_return_after _ _ _ _ _ (fun a b val Early=>ordinary_while compact_guard compact_step (byte_assign_exit compact_step eq_refl) a b _ Early) R3) as (endst & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(While compact_guard compact_step,entry)=(None,endst)) in Loop.
assert(Init:has_word entry(strlit "o")(n2w 1)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(counted_compact_output entry endst _ Init Loop) as (w & W & Size).
assert(B:@terminating_budget F (While compact_guard compact_step)(1+heapEnd)).
{ apply(key_byte_loop "nibs" _ _ 2);[exact compact_reads|..];vm_compute;repeat split;discriminate || reflexivity. }
pose proof(B entry None endst (mapped_preserved _ _ _ _ Setup M) Loop ltac:(discriminate)) as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite W in Ret;destruct(_<=?_) in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64)) with 1 in Size;lia].
Qed.
End Qz3e4.

Module Qz3e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Lemma finish_field_word {F} (s:state 64 F) key ptr off w got:
has_word s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->
eval s (panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn [eval] in Read;rewrite(increment_eval _ _ _ _ Ptr) in Read;
cbn [ValWord mem_load mem_load_f] in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qz3e5.

Module Qz3e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Lemma measured_lookup_0:FLOOKUP guest_table(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(compact_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma measured_lookup_1:FLOOKUP guest_table(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(function_body guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma compact_sets_length {F} (s t:state 64 F) args:mapped s ->
evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->
exists w,has_word t(strlit "clen")w /\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & _ & L & Run & ->).
unfold lookup_code in L;rewrite(proj1 M),measured_lookup_0 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(compact_encoded_length entry _ _ M Run) as (w & -> & B).
exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition compact_length_pair:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq(If _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ program)))) _) _))))=>program|_=>panLang.Skip end.
End Qz3e6.

Module Qz3e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e6.
Definition extend_prepare:=match function_body guestFn__node_rlp_begin with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
End Qz3e7.

Module Qz3e8.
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
Import Qzd4 Qz343 Qzc7 Qzf0 Qz171 Qz2c1 Qz99 Qz8e Qz75.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import Qzc Qzd5 Qz96 Qz22 Qz9d Qzb1.
Lemma compact_write_step {F} (s t:state 64 F) dst o len:
has_word s(strlit "dst")dst ->has_word s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->
evaluate(compact_step,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len.
Proof.
intros D O Below Room Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite (proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o) by(rewrite <-(n2w_w2n o) at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ s u (dst+o)%w (w2n dst) len Addr ltac:(lia) Store) as (_ & _ & Keep).
destruct(seq_done _ _ _ _ Tail) as (v & A & B).
destruct(assignment_state _ _ _ _ A) as (x & _ & ->);destruct(assignment_state _ _ _ _ B) as (y & _ & ->);exact Keep.
Qed.
Lemma compact_step_counter {F} key delta (s t:state 64 F) w:counter_effect key compact_step=Some delta ->
has_word s key w ->evaluate(compact_step,s)=(None,t) ->has_word t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(counter_effect_sound key compact_step _ Check s w W) as Next;rewrite Run in Next;exact Next. Qed.
Lemma compact_write_loop {F} (s t:state 64 F) dst n i o:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->has_word s(strlit "i")i ->
has_word s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(While compact_guard compact_step,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
remember(clock s) as fuel;revert s t i o Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s compact_guard) as [[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active;[|injection Run as <-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active)) as (idx & lim & Ix & Nx & Less).
unfold has_word in Ix;rewrite I0 in Ix;injection Ix as <-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim)) in Nx;rewrite Nn in Nx;injection Nx as <-.
destruct(clock s=?0) eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(compact_step,dec_clock s)) as [[r|] mid] eqn:Step;
[pose proof(byte_assign_exit compact_step eq_refl _ _ _ Step);destruct r;contradiction || discriminate Run|].
assert(Off:w2n o<w2n n/2+2) by lia.
pose proof(compact_write_step (dec_clock s) mid dst o _ D O Off Space Step) as First.
pose proof(compact_step_counter (strlit "i") 2 (dec_clock s) mid i eq_refl I0 Step) as NextI.
pose proof(compact_step_counter (strlit "o") 1 (dec_clock s) mid o eq_refl O Step) as NextO.
pose proof(compact_step_counter (strlit "n") 0 (dec_clock s) mid n eq_refl Nn Step) as NextN.
pose proof(compact_step_counter (strlit "dst") 0 (dec_clock s) mid dst eq_refl D Step) as NextD.
rewrite (proj1 WORD_ADD_0) in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step) as Clock;cbn [clock dec_clock set_clock] in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2) by(rewrite !frame_slot_offset by lia;lia).
pose proof(IH (clock mid) ltac:(lia) mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run) as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.

Import Qz32d Qz1d9.
Definition compact_first_byte:=match compact_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Lemma first_compact_byte {F} (s t:state 64 F) dst len:
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w 0) ->0<len ->
evaluate(compact_first_byte,s)=(None,t) ->unchanged_around_bytes s t (w2n dst) len /\
(exists i,has_word t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(if_normal_side _ _ _ _ _ E) as [Even|Odd].
- destruct(byte_write_range (Var Local(strlit "dst")) _ s t dst (w2n dst) len D ltac:(lia) Even) as (Loc & _ & Keep);
split;[exact Keep|split;[exists(n2w 0);unfold has_word;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(seq_done _ _ _ _ Odd) as (u & Byte & Assign).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) len D ltac:(lia) Byte) as (Loc & _ & Keep).
destruct(assignment_state _ _ _ _ Assign) as (v & [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem compact_encoding_range {F} (s t:state 64 F) dst n ret:
has_word s(strlit "dst")dst ->has_word s(strlit "n")n ->w2n n+2<dimword 64 ->
w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(compact_body,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E) as (flag & u & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (i & v & [= <-] & R2 & ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;assert(NoEarly:forall(a b:state 64 F) val,evaluate(p,a)<>(Some(panSem.Return val),b)) end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn [evaluate_body] in Early.
destruct(eval a _) as [[[w]| | ]|];try discriminate Early;destruct(negb _) in Early;
lazymatch type of Early with evaluate(?p,_)=_=>exact(byte_assign_exit p eq_refl _ _ _ Early) end. }
destruct(seq_return_after _ _ _ _ _ NoEarly R2) as (before & Setup & Rest).
change(evaluate(compact_first_byte,entry)=(None,before)) in Setup.
assert(De:has_word entry(strlit "dst")dst /\has_word entry(strlit "n")n /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(first_compact_byte _ _ _ (w2n n/2+2) (proj1 De)(proj2(proj2 De)) ltac:(lia) Setup) as (First & (index & Ix) & Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (o & z & [= <-] & R3 & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b val Early=>ordinary_while compact_guard compact_step (byte_assign_exit compact_step eq_refl) a b _ Early) R3) as (last & Loop & Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st) in * end.
assert(LoopKeys:has_word row(strlit "dst")dst /\has_word row(strlit "n")n /\has_word row(strlit "i")index /\has_word row(strlit "o")(n2w 1)).
{ unfold row,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst") ltac:(discriminate)),(Other(strlit "n") ltac:(discriminate));unfold has_word in *;intuition. }
destruct LoopKeys as (Dr & Nr & Ir & Or).
pose proof(compact_write_loop row last dst n index (n2w 1) Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia) Fit Space Loop) as Tail.
pose proof(return_local_state _ _ _ _ Ret) as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End Qz3e8.

Module Qz3e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e6.
Definition leaf_value_length:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition leaf_value_ptr:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition leaf_value_sum:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[leaf_value_ptr;leaf_value_length]
(Assign Local payload_key(Op Add[Var Local payload_key;Var Local(strlit "vl")])).





Import Qz3e7.
Definition compact_encode_call:=match compact_length_pair with Seq p _=>p|_=>panLang.Skip end.


Lemma bytes_measure_readonly {F}:@preserves_call F(strlit "rlp_bytes_encoded_len").
Proof. apply(arithmetic_functions_sound 4);vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qz3e9.

Module Qz3ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Definition compact_size_word(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma compact_size_nat n:w2n(compact_size_word n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2) by(rewrite w2n_lsr;reflexivity).
unfold compact_size_word;rewrite frame_slot_offset;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64) with 18446744073709551616 in *;lia].
Qed.
Definition reserve_compact:=match extend_prepare with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Lemma reserved_compact {F} (s t:state 64 F) hp n:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nlen")n ->evaluate(reserve_compact,s)=(None,t) ->
has_word t(strlit "cbuf")hp /\memory t=memory s /\w2n hp+(w2n n/2+2)<=w2n heap_limit /\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(compact_size_word n)]=Some(b,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(heap_alloc_return entry z (compact_size_word n) val C eq_refl Run) as (p & Old & Room & End & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Fit);rewrite compact_size_nat in Room.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n heap_limit) with 2952790016 in End;change(dimword 64) with 18446744073709551616;lia.
Qed.

Local Opaque guest_table.
Theorem compact_call_range {F} (s t:state 64 F) dst n:
code s=guest_table ->has_word s(strlit "cbuf")dst ->has_word s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->
evaluate(compact_encode_call,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One _)) as [ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n)) in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst)) in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl"))) as [leaf|];[|discriminate Args];injection Args as <-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,measured_lookup_0 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(compact_encoding_range entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End Qz3ea.

Module Qz3eb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzb Qz75 Qz1f.
Open Scope N_scope.


Import Qz8e.
Definition slot_shape {F} (s:state 64 F) key:=option_map (@shape_of 64) (FLOOKUP(locals s)key).
Definition keeps_slot_shape {F} key (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> resumes r -> slot_shape t key=slot_shape s key.
Lemma while_keeps_slot_shape {F} key g b : @keeps_slot_shape F key b -> @keeps_slot_shape F key (While g b).
Proof.
intros body s;remember (clock s) as k;revert s Heqk;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[|injection E as <- <-;reflexivity].
destruct (clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as spent;cbn [clock set_clock dec_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (body _ _ _ B Logic.I)|
rewrite (IH (clock u) ltac:(lia) u eq_refl t r E ok);exact (body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked (p:prog 64) : bool :=
match p with
| Assign Local name _=>true
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>shape_checked b
| Seq a b | If _ a b=>shape_checked a && shape_checked b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>true
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma restored_shape {F} key name (s u t:state 64 F) :
slot_shape u key=slot_shape t key ->
(key<>name -> slot_shape t key=slot_shape s key) ->
option_map (@shape_of 64)(FLOOKUP (res_var (locals u) (name,FLOOKUP (locals s) name)) key)=slot_shape s key.
Proof. intros E same;unfold slot_shape in *;rewrite FLOOKUP_pan_res_var_thm;destruct (decide _) as [->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma checked_slot_update {F} key name (st:state 64 F) value:
is_valid_value st Local name value=true ->slot_shape(set_var name value st)key=slot_shape st key.
Proof.
unfold is_valid_value,slot_shape;cbn [lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma shape_checked_sound {F} key p : shape_checked p=true -> @keeps_slot_shape F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot_shape,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;unfold slot_shape;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[apply checked_slot_update,V|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;contradiction];injection E as <- <-.
exact(checked_slot_update key name st v V).
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_shape key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;unfold slot_shape;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qz3eb.

Module Qz3ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Definition measure_compact_tail:=match compact_length_pair with Seq _ p=>p|_=>panLang.Skip end.
Lemma measure_tail_readonly {F}:@preserves_data F measure_compact_tail.
Proof.
apply(arithmetic_body_sound (arithmetic_function 5)(arithmetic_functions_sound 5));vm_compute;reflexivity.
Qed.
Definition outside_compact_heap (base cell:word 64):=w2n cell+8<=w2n base \/ w2n heap_limit<=w2n cell.
Theorem prepared_key_footprint {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(extend_prepare,s)=(None,t) ->
forall a,outside_compact_heap hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(reserve_compact,entry)=(None,allocated)) in Alloc.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(reserved_compact entry allocated hp nw Code Hp Fit Nlen Alloc) as (Buf & Same & Space & Nfit).
destruct(normal_decl _ _ _ _ _ _ R2) as (leaf & last & _ & R3 & ->).
destruct(seq_done _ _ _ _ R3) as (mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st) in *;set(mark:=p) in * end.
assert(CodeA:code allocated=guest_table) by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc) Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst (read_only_sound _ Qza2.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark) CodeA).
assert(Bm:has_word mid(strlit "cbuf")hp).
{ unfold has_word;rewrite(framed_sound(strlit "cbuf") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:has_word mid(strlit "nlen")nw).
{ unfold has_word;rewrite(framed_sound(strlit "nlen") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound(strlit "nlen") reserve_compact eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(seq_done _ _ _ _ Pair) as (encoded & Compact & Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt heap_limit);lia) Compact) as Range.
assert(C:code encoded=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(measure_tail_readonly encoded last None C Measure)) as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded) in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold outside_compact_heap in Away;lia.
Qed.
End Qz3ec.

Module Qz3ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3e3 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Definition child_begin_tail:=match fill_push_tail with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
Definition child_header (parent node:word 64):field_writes:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F) key q off e v:
has_word s key q ->eval s e=Some(ValWord v) ->
evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
forall a,memory t a=if decide(a=(q+n2w off)%w) then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(stored_word s t _ e _ v (increment_eval s key q (n2w off) Base) Value Run) as (_ & Cell & Away).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(increment_eval _ _ _ _ Base),Value in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as <-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _) as [->|N];auto.
Qed.
Theorem child_header_installed {F} (s t:state 64 F) q parent node:
has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
evaluate(fill_push_tail,s)=(None,t) ->
exists u,evaluate(child_begin_tail,u)=(None,t) /\ locals u=locals s /\ globals u=globals s /\ code u=code s /\
forall a,memory u a=written_value q(child_header parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(seq_done _ _ _ _ Run) as (x & A & R1);destruct(seq_done _ _ _ _ R1) as (y & B & R2);
destruct(seq_done _ _ _ _ R2) as (u & D & Tail).
destruct(header_store s x _ q 0 (Var Local(strlit "top")) parent Cf Top A) as (Lx & Gx & Mx).
assert(Cx:has_word x(strlit "cf")q) by(unfold has_word;rewrite Lx;exact Cf).
assert(Nx:has_word x(strlit "child")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ q 8 (Var Local(strlit "child")) node Cx Nx B) as (Ly & Gy & My).
assert(Cy:has_word y(strlit "cf")q) by(unfold has_word;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16 (panLang.Const(n2w 0)) (n2w 0) Cy eq_refl D) as (Lu & Gu & Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
-
intro a;rewrite Mu,My,Mx;reflexivity.
Qed.

Import Qz2fc.


Lemma header_outside q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->
written_value q(child_header parent node)a old=old.
Proof.
intros Room Away;cbn [child_header written_value];repeat match goal with |-context[decide ?p]=>destruct(decide p) as [Eq|?];[subst a;rewrite frame_slot_offset in Away by lia;lia|] end;reflexivity.
Qed.
Lemma begin_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qz3ed.

Module Qz3ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Lemma surviving_scalar {F} (s t:state 64 F) p key w:
shape_checked p=true ->has_word s key w ->evaluate(p,s)=(None,t) ->exists v,has_word t key v.
Proof.
intros Q W Run;pose proof(shape_checked_sound key p Q s t None Run I) as Shape;unfold slot_shape in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t) key) as [[[v]| |]|] eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma begin_scalar_writes {F} (s t:state 64 F) fr buf len pay ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")buf ->has_word s(strlit "clen")len ->has_word s payload_key pay ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & D & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
destruct(header_store s u _ fr 24 (Var Local(strlit "cbuf")) buf Fr Buf A) as (Lu & Gu & Mu).
assert(FrU:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(L:has_word u(strlit "clen")len) by(unfold has_word;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32 (Var Local(strlit "clen")) len FrU L B) as (Lv & Gv & Mv).
assert(FrV:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact FrU).
assert(P:has_word v payload_key pay) by(unfold has_word;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40 (Var Local payload_key) pay FrV P D) as (_ & Gz & Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem begin_preserves_separated {F} (s t:state 64 F) hp fr ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "fr")fr ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
forall a,outside_compact_heap hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (cl & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;set(choose:=p) in *;
destruct(seq_return_after choose _ _ _ _ (fun a b v R=>ordinary_or_raise_sound choose eq_refl a b (Some(panSem.Return v)) R) Run) as (mid & Prepare & Stores) end.
assert(Initial:has_word entry(strlit "cbuf")(n2w 0) /\has_word entry(strlit "clen")(n2w 0) /\has_word entry payload_key(n2w 0)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as (Buf & Len & Pay).
destruct(surviving_scalar entry mid choose _ _ eq_refl Buf Prepare) as (b & Wb);
destruct(surviving_scalar entry mid choose _ _ eq_refl Len Prepare) as (l & Wl);
destruct(surviving_scalar entry mid choose _ _ eq_refl Pay Prepare) as (p & Wp).
assert(Fm:has_word mid(strlit "fr")fr).
{ unfold has_word;rewrite(framed_sound(strlit "fr") choose eq_refl _ _ _ Prepare I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(begin_scalar_writes mid last fr b l p _ Fm Wb Wl Wp Stores) as [_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(if_or_skip _ _ entry mid Prepare) as [(w & _ & _ & Exec)| ->];[exact(prepared_key_footprint entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qz3ee.

Module Qz3ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Theorem initialized_child_links {F} (s t:state 64 F) q parent node hp:
code s=guest_table ->has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit -> w2n heap_limit<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(fill_push_tail,s)=(None,t) ->
has_word t(strlit "top")q /\
memory t q=panSem.Word parent /\memory t(q+n2w 8)%w=panSem.Word node /\
forall a,outside_compact_heap hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(child_header_installed s t q parent node Cf Top Node E) as (u & Tail & Lu & Gu & Cu & Mu).
destruct(seq_done _ _ _ _ Tail) as (v & Call & Assign).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs) in Args;
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Cf,Node in Args;injection Args as <-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,C,begin_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fr:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(begin_preserves_separated entry z hp q ret (eq_trans Cu C) H Bounded (proj1 Fr) Run) as Rest.
destruct(assignment_state _ _ _ _ Assign) as (value & Val & ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value) in Val;rewrite Lu,Cf in Val;injection Val as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(child_header parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try (unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);try (intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(child_header parent node)) by repeat constructor.
split;[specialize(Cells 0 (or_introl eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0) in Cells;exact Cells|split].
- specialize(Cells 8 (or_intror eq_refl));rewrite read_written_offset in Cells by (exact Valid || (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try (intro Eq;subst a;rewrite frame_slot_offset in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply header_outside;assumption.
Qed.

Import Qz3aa.
End Qz3ef.

Module Qz3f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Parameters.
Import Qz3aa.
Fixpoint packed_rlp_links (m:word 64->word_lab 64) low (frames:list(word 64)):Prop:=match frames with
|[]=>low<=scratchEnd
|q::rest=>low<=w2n q /\q<>n2w 0 /\m q=panSem.Word(parent_of rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma packed_rlp_space m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as [|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as (Base & _ & _ & Tail);specialize(IH _ Tail);cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition walk_slots sp:=(sp-scratchStart)/48.
Definition walk_rank (sp:word 64) (frames:list(word 64)):=1+2*walk_slots(w2n sp)+N.of_nat(List.length frames).
Definition scratch_walk_limit:=1+2*walk_slots scratchEnd.


Definition packed_walk {F} (s:state 64 F) sp frames:=
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s top_key(parent_of frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma packed_walk_rank {F} (s:state 64 F) sp frames:packed_walk s sp frames ->0<walk_rank sp frames<=scratch_walk_limit.
Proof.
intros(_ & Low & _ & Chain);pose proof(packed_rlp_space _ _ _ Chain);unfold walk_rank,scratch_walk_limit,walk_slots;lia.
Qed.
Definition push_or_pop (sp next:word 64)(before after:list(word 64)):Prop:=
(exists q,after=q::before /\w2n next+48<=w2n sp) \/
(exists q,before=q::after /\w2n next<=w2n sp).
Lemma walk_move_decreases sp next before after:scratchStart<=w2n next ->
push_or_pop sp next before after -> walk_rank next after<walk_rank sp before.
Proof.
intros Low [(q & -> & Drop)|(q & -> & Drop)];unfold walk_rank,walk_slots;cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition scratch_walk_sites {F} root (start:state 64 F):=
(forall s,reached root start (While stack_guard rlp_walk) s ->mapped s ->exists sp frames,packed_walk s sp frames) /\
(forall s t sp frames,reached root start (While stack_guard rlp_walk) s ->mapped s ->
packed_walk s sp frames ->trie_loop_on stack_guard s ->clock s<>0 ->evaluate(rlp_walk,dec_clock s)=(None,t) ->
trie_loop_on stack_guard t ->exists next after,packed_walk t next after /\push_or_pop sp next frames after).
Theorem scratch_walk_work {F} root (start:state 64 F):scratch_walk_sites root start ->
reached_budget root start (While stack_guard rlp_walk)
(4+(4+segment_price rlp_walk fill_step_ticks)*scratch_walk_limit).
Proof.
intros (Entry & Step) s r t k Site M Run Good Work;destruct(Entry s Site M) as (sp & frames & Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While stack_guard rlp_walk)st /\mapped st /\
((~trie_loop_on stack_guard st /\j=0) \/exists ptr chain,packed_walk st ptr chain /\j=walk_rank ptr chain)).
eapply N.le_trans with (m:=4+(4+segment_price rlp_walk fill_step_ticks)*walk_rank sp frames);
[|pose proof(packed_walk_rank _ _ _ Layout);nia].
eapply(ranked_fine_work statement_steps stack_guard rlp_walk inv (segment_price rlp_walk fill_step_ticks));
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u (Here & Map & View) Guard NZ Clock Body NT.
assert(On:trie_loop_on stack_guard st) by(exists w;auto).
destruct View as [(Off & _)|(ptr & chain & Stack & ->)];[contradiction|].
split;[intros h H;exact(fill_fine_row (dec_clock st) res u h Map Body NT H)|].
pose proof(packed_walk_rank _ _ _ Stack) as B;destruct res as [exit|];[destruct exit|];try lia.
- exfalso;exact(row_free_sound rlp_walk eq_refl F _ _ Body).
- assert(Next:reached root start(While stack_guard rlp_walk)u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(mapped_preserved _ _ _ _ Body Map) as Mu;destruct(classical_dec(trie_loop_on stack_guard u)) as [Active|Off].
+ destruct(Step st u ptr chain Here Map Stack On ltac:(lia) Body Active) as (next & after & Packed & Move).
exists(walk_rank next after);split;[apply walk_move_decreases;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End Qz3f0.

Module Qz3f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Example push_tail_global:call_global_check (strlit "scratch_ptr")(preserves_key (strlit "scratch_ptr") 16) fill_push_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packed_link_frame m m' frames low lower:lower<=low ->
packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->
packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as [|p rest IH];intros low lower Le Chain Same.
- cbn [packed_rlp_links] in *;lia.
- destruct Chain as (Base & NZ & Link & More);cbn [packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH (w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem packed_child_push {F} (s t:state 64 F) sp fp hp node frames:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key (parent_of frames) ->packed_rlp_links(memory s)(w2n sp) frames ->
has_word s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n fp ->
evaluate(fill_push_arm,s)=(None,t) ->
exists q,w2n fp<=w2n q /\ w2n q+48<=w2n sp /\ has_word t top_key q /\
packed_walk t q (q::frames) /\
memory t(q+n2w 8)%w=panSem.Word node /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "cf")q /\has_word entry top_key (parent_of frames) /\has_word entry(strlit "child")node).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s) by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(initialized_child_links entry u q (parent_of frames) node hp (eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q)) H Fit ltac:(lia) ltac:(pose proof(w2n_lt sp);lia) Fill)
as (New & Link & Node & Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold outside_compact_heap;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply leave_word;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr")) by(exact(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 16) fill_push_tail push_tail_global entry u _ (eq_trans Cz C) Fill)).
unfold packed_walk;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n heap_limit) with 2952790016 in Ordered;lia|].
split;[apply leave_word;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0) in Above;lia|split;[exact Link|]]].
apply(packed_link_frame (memory s) (memory u) frames (w2n sp) (w2n q+48) Room Stack);intros;apply Outside;auto.
Qed.
End Qz3f1.

Module Qz3f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz3e2 Qz3df Qz3de.
Import lemmas.
Definition prepend_header:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local payload_key]fill_buffer.
End Qz3f2.

Module Qz3f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3e3 Qz3d6 Qza1 Qz32d.
Definition scan_choices:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _))))=>p|_=>panLang.Skip end.
Definition needs_readers:=[strlit "_node_needs_rlp"].
Lemma scan_readonly {F} p (s t:state 64 F) r:arithmetic_body (reader_env needs_readers) p=true ->
code s=guest_table ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(arithmetic_body_sound _ (checked_readers_sound needs_readers _) p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma scan_returns_index {F} (s t:state 64 F):
evaluate(While child_guard child_step,s)=(None,t) ->exists i,has_word t(strlit "i")i.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s child_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active.
- destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s)) as [[r|] mid] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step) as Ordinary;destruct r;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
exact(IH (clock mid) ltac:(lia) mid t eq_refl E).
- injection E as <-;unfold child_guard,truth_word,child_limit in G;cbn [local_arg eval extra.OPT_MMAP] in G.
destruct(FLOOKUP(locals s)(strlit "i")) as [[[i]| |]|] eqn:L;try discriminate G;exists i;exact L.
Qed.

Theorem scan_frame_cell {F} (s t:state 64 F) top a:
code s=guest_table ->has_word s(strlit "top")top ->a<>(top+n2w 16)%w ->
evaluate(scan_choices,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(if_normal_side _ _ _ _ _ E) as [Ext|Other].
- destruct(if_normal_side _ _ _ _ _ Ext) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(seq_done _ _ _ _ Take) as (u & Store & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(scan_readonly p u t None eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Store) Code) Tail) end.
exact(proj2(proj2(stored_word s u _ (panLang.Const(n2w 1)) _ (n2w 1) (increment_eval s _ top (n2w 16) Top) eq_refl Store)) a Away).
- destruct(if_normal_side _ _ _ _ _ Other) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(normal_decl _ _ _ _ _ _ Take) as (v & u & Read & Run & ->).
destruct(seq_done _ _ _ _ Run) as (mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(While child_guard child_step,entry)=(None,mid)) in Loop.
destruct(scan_returns_index entry mid Loop) as (i & Idx).
assert(T:has_word mid(strlit "top")top).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop I).
unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(stored_word mid u _ (Var Local(strlit "i")) _ i (increment_eval mid _ top (n2w 16) T) Idx Store)) a Away).
rewrite(scan_readonly (While child_guard child_step) entry mid None eq_refl Code Loop);reflexivity.
Qed.

Import Qz3aa Qz96 Qz9d.
End Qz3f3.

Module Qz3f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz3e0.
Import Qz1f Qz22 Qz3e5 Qz2fc Qz3f3 Qzcb.
Lemma finish_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.



Definition branch_select:=match scan_choices with If _ _ p=>p|_=>panLang.Skip end.
End Qz3f4.

Module Qz3f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Definition root_setup := match function_body guestFn__node_rlp_fill with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq a (Seq b (Seq c (Seq d _))))) =>
Seq a (Seq b (Seq c d))
| _ => panLang.Skip end.

Example setup_keeps_scratch :
call_global_check (strlit "scratch_ptr") (preserves_key (strlit "scratch_ptr") 16) root_setup=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packed_root_entry {F} (s t:state 64 F) fr node hp:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(root_setup,s)=(None,t) ->
packed_walk (set_var top_key (ValWord fr) t) fr [fr] /\
memory t(fr+n2w 8)%w=panSem.Word node /\has_word t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) root_setup setup_keeps_scratch s t _ C Run) as Scratch.
assert(FrT:has_word t(strlit "fr")fr) by(unfold has_word;rewrite(framed_sound (strlit "fr") root_setup eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(seq_done _ _ _ _ Run) as (x & A & R1).
destruct(seq_done _ _ _ _ R1) as (y & B & R2).
destruct(seq_done _ _ _ _ R2) as (u & D & Call).
destruct(header_store s x _ fr 0 (panLang.Const(n2w 0)) (n2w 0) Fr eq_refl A) as (Lx & Gx & Mx).
assert(Fx:has_word x(strlit "fr")fr) by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8 (Var Local(strlit "node")) node Fx Nx B) as (Ly & Gy & My).
assert(Fy:has_word y(strlit "fr")fr) by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16 (panLang.Const(n2w 0)) (n2w 0) Fy eq_refl D) as (Lu & Gu & Mu).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(FE:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(begin_preserves_separated entry z hp fr ret Cu HE Fit FE Exec) as Rest.
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n heap_limit<=w2n fr) by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Sep:forall i j, i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite <-((proj1 WORD_ADD_0) fr) at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0) in Low;lia|exact(conj Root Room)]].
Qed.
End Qz3f5.

Module Qz3f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5 Qzaf Qz1f1.
Definition walk_allocator f:=bool_decide(f=strlit "alloc" \/ f=strlit "scratch_alloc").
Definition walk_helpers:=fold_left add_arena_routine fill_helpers walk_allocator.
Lemma walk_allocator_sound {F}:@arena_env F walk_allocator.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as [->| ->];[apply alloc_arena_call|].
intros vs pc ls sh Look s t ret M Arenas Run.
destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look) as (n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n ret Arenas (proj1 M) Arg Run).
Qed.
Lemma walk_helpers_sound {F}:@arena_env F walk_helpers.
Proof. exact (@fold_arena_env F _ _ (@walk_allocator_sound F)). Qed.
Example walk_arenas_checked:arena_check walk_helpers rlp_walk=true /\arena_check walk_helpers root_setup=true.
Proof. vm_compute;auto. Qed.
Theorem walk_keeps_arenas {F}:@arena_effect F rlp_walk.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj1 walk_arenas_checked)). Qed.
Theorem root_setup_keeps_arenas {F}:@arena_effect F root_setup.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj2 walk_arenas_checked)). Qed.
End Qz3f6.

Module Qz3f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Definition root_begin_call:=match root_setup with Seq _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Theorem initialized_node_operand {F} (s t:state 64 F):code s=guest_table ->
evaluate(root_begin_call,s)=(None,t) ->exists node,has_word s(strlit "node")node.
Proof.
intros C Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as
(vs & p & ls & rt & ret & z & Args & Look & Run & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "fr");Var Local(strlit "node")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "fr")) as [f|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "node")) as [n|] eqn:N;[|discriminate];injection Args as <-.
unfold lookup_code in Look;rewrite C,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & R & _).
lazymatch type of R with eval ?st _=_=>set(entry:=st) in R end.
assert(V:FLOOKUP(locals entry)(strlit "node")=Some n).
{ unfold entry;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
cbn [eval extra.OPT_MMAP] in R;rewrite V in R;destruct n as [[w]| |];try discriminate R.
exists w;exact N.
Qed.
End Qz3f7.

Module Qz3f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Definition root_body:=match function_body guestFn__node_rlp_fill with
|DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition fill_loop_tail:=match root_body with
|Seq _ (Seq _ (Seq _ (Seq _ (Dec _ _ _ p))))=>p|_=>panLang.Skip end.




Import Qzaf.
End Qz3f8.

Module Qz3f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Definition marks_walk_tail (p:prog 64):=match p with
|Seq(While _ (Dec k _ _ _)) _=>bool_decide(k=strlit "nd")
|_=>false end.

Theorem first_fill_path {F} (s dest:state 64 F):
mapped s ->guest_arenas s ->
caller_path marks_walk_tail fill_loop_tail dest (function_body guestFn__node_rlp_fill) s ->
guest_arenas dest /\exists q node,packed_walk dest q [q] /\memory dest(q+n2w 8)%w=panSem.Word node.
Proof.
intros Map Arenas P;pose proof(proj1 Map) as C;pose proof Arenas as (hp & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _).
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl P)
as (p & ls & sh & rv & u & (vs & [= <-] & L & _) & Mark & Tail).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark) as [-> ->].
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl Tail)
as (pc & locals0 & rt & v & z & (vs & [= <-] & Look & _) & Alloc & Run).
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code s) in Look;rewrite C,scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
pose proof(mapped_preserved _ _ _ _ Alloc Map) as MapZ.
lazymatch type of Alloc with evaluate(_,?st)=_=>pose proof(scratch_preserves_arenas st z (n2w 48) _ Arenas C eq_refl Alloc) as ArenaZ end.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0)) in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room Order);change(w2n q+48<=w2n sp) in Room.
lazymatch type of Run with caller_path _ _ _ _ ?st=>set(entry:=st) in Run end.
assert(Q:has_word entry(strlit "fr")q).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }

lazymatch type of Run with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl Run) as (x & A & P1) end.
lazymatch type of P1 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P1) as (y & B & P2) end.
lazymatch type of P2 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P2) as (u & D & P3) end.
lazymatch type of P3 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P3) as (last & Call & P4) end.
assert(Setup:evaluate(root_setup,entry)=(None,last)).
{ eapply Qz3f8.normal_sequence;[exact A|eapply Qz3f8.normal_sequence;[exact B|eapply Qz3f8.normal_sequence;[exact D|exact Call]]]. }
pose proof(evaluate_code_invariant _ _ _ _ A) as Cx;pose proof(evaluate_code_invariant _ _ _ _ B) as Cy;pose proof(evaluate_code_invariant _ _ _ _ D) as Cu.
destruct(initialized_node_operand u last (eq_trans Cu(eq_trans Cy(eq_trans Cx(eq_trans Cz C)))) Call) as (node & Orig).
assert(Node:has_word entry(strlit "node")node).
{ unfold has_word in *;rewrite (proj1(store_keeps_bindings _ _ _ _ D)),(proj1(store_keeps_bindings _ _ _ _ B)),(proj1(store_keeps_bindings _ _ _ _ A)) in Orig;exact Orig. }
destruct(packed_root_entry entry last q node hp (eq_trans Cz C) Q Node S H Fit
ltac:(lia) ltac:(lia) Setup) as (Packed & Child & Fr).
pose proof(word_path_decl marks_walk_tail fill_loop_tail dest last top_key One (Var Local(strlit "fr")) fill_loop_tail q eq_refl Fr P4) as Final.
pose proof(marked_state marks_walk_tail fill_loop_tail _ _ eq_refl Final) as Eq.
subst dest;split;[exact(root_setup_keeps_arenas entry last None MapZ ArenaZ Setup Logic.I)|];exists q,node;exact(conj Packed Child).
Qed.
End Qz3f9.

Module Qz3fa.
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
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz1b8.
Import Qz3d7 Qz3d8 Qz1ee.
Import Qz3d9 Qz3da.
Import Qz3db.
Import Qz13b Qz20.
Definition copy_frontier (dst:word 64):=N.max(w2n dst)(heapEnd+31).
Definition reached_copy_cursor {F} (s:state 64 F) (dst len:word 64):=
exists x,w2n dst+x<=copy_frontier dst /\has_word s(strlit "dst")dst /\has_word s(strlit "n")len /\has_word s(strlit "i")(n2w x).
Lemma bounded_copy_loop {F} g p d dst len:
writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->
forall (s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(While g p,s)=(None,t) ->
reached_copy_cursor t dst len /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Head Ordinary Step Dst Len Stride Fit s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t M Cursor E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:Guard;try discriminate E.
destruct(negb _) eqn:Go;[|apply Bool.negb_false_iff in Go;apply bool_decide_spec in Go;subst w;injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as Done;rewrite Body in Done;destruct r;contradiction || discriminate E. }
destruct Cursor as (x & Limit & D & Nn & I).
destruct(first_store_address p (dec_clock s) u Head (proj2 M) Body) as (w' & A & Inside).
rewrite(dst_index_value (dec_clock s) dst (n2w x) D I) in A;injection A as <-;rewrite frame_slot_offset in Inside by lia.
assert(New:reached_copy_cursor u dst len).
{ exists(x+d);split;[unfold copy_frontier;lia|].
pose proof(counter_effect_sound _ p _ Dst (dec_clock s) _ D) as D';pose proof(counter_effect_sound _ p _ Len (dec_clock s) _ Nn) as N';pose proof(counter_effect_sound _ p _ Step (dec_clock s) _ I) as I'.
rewrite Body in D',N',I';cbn [effect_post] in D',N',I';rewrite(proj1 WORD_ADD_0) in D',N';rewrite word_add_n2w in I';auto. }
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
exact(IH (clock u) ltac:(lia) u eq_refl t (mapped_preserved _ _ _ _ Body M) New E).
Qed.

Definition copy_stage {F} dst len p:=@cannot_return F p /\forall (s t:state 64 F),mapped s ->
reached_copy_cursor s dst len ->evaluate(p,s)=(None,t) ->reached_copy_cursor t dst len.
Lemma loop_stage {F} g p d dst len:writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->@copy_stage F dst len (While g p).
Proof.
intros H O I D Nn S Fit;split;[apply copy_loop_no_return,O|intros s t M C E;exact(proj1(bounded_copy_loop _ _ _ _ _ H O I D Nn S Fit _ _ M C E))].
Qed.
Lemma optional_copy_stages {F} dst len g p q:@copy_stage F dst len p ->@copy_stage F dst len q ->
@copy_stage F dst len (If g(Seq p q) Skip).
Proof.
intros (Np & P) (Nq & Q);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[|rewrite evaluate_eqn in E;discriminate E].
destruct(seq_return_after _ _ _ _ _ Np E) as (u & _ & B);exact(Nq _ _ _ B).
- intros s t M C E;destruct(if_or_skip _ _ _ _ E) as [(v & _ & _ & Both)| ->];[|exact C].
destruct(seq_done _ _ _ _ Both) as (u & A & B);exact(Q _ _ (mapped_preserved _ _ _ _ A M)(P _ _ M C A) B).
Qed.

Theorem completed_memcpy_length {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->copy_frontier dst<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
w2n dst+w2n len<=copy_frontier dst.
Proof.
intros M D Len Fit E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n")memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:reached_copy_cursor start dst len).
{ exists 0;split;[unfold copy_frontier;lia|unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]. }
set(i:=strlit "i");set(n:=strlit "n").
assert(Wide:@copy_stage F dst len (If(alignment_test memcpy_parts)(Seq(chunk i n 32(wide_block memcpy_parts))(chunk i n 8(word_block memcpy_parts))) Skip)).
{ apply optional_copy_stages;[apply(loop_stage _ _ 32)|apply(loop_stage _ _ 8)];try reflexivity;try exact Fit;lia. }
destruct Wide as (No & Wide);destruct(seq_return_after _ _ _ _ _ No Body) as (u & Phase & Rest).
pose proof(Wide start u M C Phase) as Cu;pose proof(mapped_preserved _ start _ _ Phase M) as Mu.
assert(Bytes:@copy_stage F dst len (chunk i n 8(byte_block memcpy_parts))) by (apply(loop_stage _ _ 8);try reflexivity;try exact Fit;lia).
destruct Bytes as (NoByte & Bytes);destruct(seq_return_after _ _ _ _ _ NoByte Rest) as (z & Phase2 & Last).
pose proof(Bytes _ _ Mu Cu Phase2) as Cz;pose proof(mapped_preserved _ _ _ _ Phase2 Mu) as Mz.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (last_byte memcpy_parts) eq_refl) Last) as (v & LastLoop & _).
destruct(bounded_copy_loop (chunk_guard i n 1 false) (last_byte memcpy_parts) 1 dst len eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(lia) Fit z v Mz Cz LastLoop)
as ((x & Bound & _ & Nv & Iv) & Exit).
change(eval v(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))) in Exit;cbn [eval] in Exit;rewrite Iv,Nv in Exit;cbn [ValWord asm.word_cmp] in Exit;rewrite word_lo_w2n,w2n_n2w,N.mod_small in Exit by lia.
destruct(x <? w2n len) eqn:Less;[discriminate Exit|apply N.ltb_ge in Less;lia].
Qed.
End Qz3fa.

Module Qz3fb.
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
Import Qzf Qzd Qzb Qz17 Qz8f Qzb1 Qza8 Qz22 Qz9c Qzd5 Qzd4 Qz171 Qz128 Qz96 Qz99 Qzc7 Qzab Qz9b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3d1 Qz82 Qz83.
Fixpoint be_width (fuel:nat) (w:word 64):N:=match fuel with
|O=>0|S rest=>if bool_decide(w=n2w 0) then 0 else 1+be_width rest (word_lsr w 8) end.
Lemma exact_be_count {F} (fuel:nat):forall (s t:state 64 F) w n,
has_word s(strlit "v")w ->has_word s(strlit "n")(n2w n) ->w2n w<256^(N.of_nat fuel) ->
evaluate(be_len_loop,s)=(None,t) ->has_word t(strlit "n")(n2w(n+be_width fuel w)).
Proof.
induction fuel as [|fuel IH].
{ intros s t w n W Count B Run;assert(Z:w=n2w 0) by(apply word_eq_w2n;change (w2n w=0);change(w2n w<1) in B;lia);subst w.
unfold be_len_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body nonzero_guard eval] in Run;rewrite W in Run;change((@None (result 64),s)=(None,t)) in Run;injection Run as <-;cbn [be_width];rewrite N.add_0_r;exact Count. }
intros s t w n W Count Bound E;unfold be_len_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body nonzero_guard eval] in E;rewrite W in E;cbn [ValWord asm.word_cmp] in E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;cbn [be_width];rewrite Z,N.add_0_r;exact Count.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
assert(Nz:0<w2n w) by (destruct(N.eq_dec(w2n w)0) as [Q|];[assert(w=n2w 0) as Eq by (apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _)) in Eq;congruence|lia]).
assert(Small:w2n(word_lsr w 8)<256^(N.of_nat fuel)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;rewrite Nat2N.inj_succ,N.pow_succ_r' in Bound;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) in *.
destruct(evaluate(b,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(byte_assign_exit b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(shift_byte_step (strlit "v") (be_tail guestFn_rlp_be_len) (dec_clock s) w W eq_refl) as V;fold b in V;rewrite Body in V.
pose proof(counter_effect_sound (strlit "n") b 1 eq_refl (dec_clock s) (n2w n) Count) as Inc;rewrite Body in Inc;cbn [effect_post] in Inc;rewrite word_add_n2w in Inc.
cbn [be_width];rewrite Z,N.add_assoc;exact(IH u t _ (n+1) V Inc Small E).
Qed.

Local Opaque be_width.
Theorem exact_be_length {F} (s t:state 64 F) w ret:
has_word s(strlit "v")w ->evaluate(function_body guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(be_width 8 w)).
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & [= <-] & Run & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ (Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) a b w eq_refl) Run) as (u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s) in *.
assert(V:has_word start(strlit "v")w) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:has_word start(strlit "n")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(exact_be_count 8 start u w 0 V Nn (w2n_lt w) Loop) as L;change(has_word u (strlit "n")(n2w(be_width 8 w))) in L;remember(be_width 8 w) as size in *.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite L in Ret;destruct(_ <=? _) in Ret;[injection Ret as -> _|discriminate Ret];reflexivity.
Qed.
End Qz3fb.

Module Qz3fc.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3d1 Qzb0.
Import Qz3fb.
Local Opaque be_width.
Definition header_width (w:word 64):=if asm.word_cmp asm.NotLower (n2w 55) w then 1 else 1+be_width 8 w.
Lemma length_guard {F} (s:state 64 F) w:has_word s(strlit "n")w ->
eval s(Cmp asm.NotLower (Const(n2w 55))(loc "n"))=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)w then n2w 1 else n2w 0)).
Proof. intro Nn;cbn [eval loc];rewrite Nn;reflexivity. Qed.
Lemma exact_header_length {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_header_len body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?guard]=>assert(G:eval s guard=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end;unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn [OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry z len val V Measure) as ->;set(n:=be_width 8 len) in *.
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st) in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn [eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exact(proj1(encoding_return _ _ _ _ _ R End)).
Qed.
Theorem exact_list_length {F} (s t:state 64 F) len ret:code s=guest_table ->has_word s(strlit "payload_len")len ->
evaluate(function_body guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval] in E;rewrite Nn in E;cbn [OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_header_len,entry)) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
apply(exact_header_length entry u len ret C);[unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Qz3fc.

Module Qz3fd.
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
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz8e Qz3fb Qz3fc Qz3d4.
Local Opaque be_width.
Lemma header_payload_result {F} prefix key (s t:state 64 F) n ret:
has_word s(strlit "ll")(n2w n) ->evaluate(sized_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)).
Proof.
intros L E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & Store & Rest).
destruct(returning_sequence (put_be_field key) word_result u t ret eq_refl Rest) as (z & Copy & Ret).
assert(Lz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field key) eq_refl _ _ _ Copy Logic.I).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;
repeat match type of Store with context[match ?v with _=>_ end]=>destruct v in Store;try discriminate Store end;
injection Store as <-;exact L. }
refine(proj1(encoding_return z t _ _ ret _ Ret)).
cbn [eval loc OPT_MMAP];rewrite Lz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma measured_be_result {F} prefix key (s t:state 64 F) w ret:
code s=guest_table ->has_word s key w ->
evaluate(measured_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+be_width 8 w)).
Proof.
intros C W Long.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs) in Args;cbn [OPT_MMAP loc eval] in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry mid w len V Measure) as ->.
lazymatch type of Write with evaluate(_,?st)=_=>apply(header_payload_result prefix key st last (be_width 8 w) ret);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Write] end.
Qed.
Theorem written_header_width {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end.
unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(evaluate(Seq (StoreByte _ _) _,s)) as [[r|] u] eqn:Short;[injection E as -> ->|].
+ destruct(after_byte_store _ _ _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;injection R as <- _;reflexivity.
+ exfalso;destruct(Qz22.seq_done _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;discriminate R.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
exact(measured_be_result (Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n") s t len ret C Nn E).
Qed.
End Qz3fd.

Module Qz3fe.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzb Qzd Qzf Qz3d4 Qz3d1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.

Import Qzd5 Qz3fd Qz3fc Qz3fb Qz3de.
Theorem exact_list_output {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)) /\encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
split;[apply(written_header_width entry z len ret C)|apply(rlp_header_output_range entry z dst len ret C)];try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma be_width_bound fuel w:be_width fuel w<=N.of_nat fuel.
Proof. revert w;induction fuel as [|fuel IH];intro w;[reflexivity|cbn [be_width];rewrite Nat2N.inj_succ;destruct(bool_decide _);[lia|specialize(IH(word_lsr w 8));lia]]. Qed.
Lemma header_width_bounds len:1<=header_width len<=9.
Proof. unfold header_width;pose proof(be_width_bound 8 len);change(N.of_nat 8) with 8 in *;destruct(asm.word_cmp _ _ _);lia. Qed.
End Qz3fe.

Module Qz3ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qz3fb Qz3fc Qz3fe.
Definition bare_octet (n first:word 64):=bool_decide(n=n2w 1) && (first<+n2w 128)%w.
Definition string_width (n first:word 64):=if bare_octet n first then 1 else header_width n+w2n n.
Local Opaque header_width.
Lemma exact_bytes_measure {F} (s t:state 64 F) n first ret:
code s=guest_table ->has_word s(strlit "n")n ->has_word s(strlit "first_byte")first ->
evaluate(function_body guestFn_rlp_bytes_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(string_width n first)).
Proof.
intros C Nn Fb E;let p:=eval hnf in (function_body guestFn_rlp_bytes_encoded_len) in change(evaluate(p,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if bare_octet n first then n2w 1 else n2w 0))) by
(cbn [eval extra.OPT_MMAP];rewrite Nn,Fb;unfold bare_octet;cbn [ValWord asm.word_cmp];
destruct(bool_decide(n=n2w 1)),((first<+n2w 128)%w);reflexivity);rewrite G in E end.
unfold string_width;destruct(bare_octet n first);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & Args & Look & Call & End & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by(vm_compute;reflexivity).
rewrite C in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look) as (v & [= <-] & Arg & ->).
pose proof(exact_header_length(set_locals ls(dec_clock s)) z n val C Arg Call) as ->;set(h:=header_width n) in *.
apply returned_expression in End;cbn [eval extra.OPT_MMAP set_var set_locals locals] in End;rewrite !FLOOKUP_UPDATE in End.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Nn.
cbn in End;rewrite Nn in End;change(Some(@ValWord 64(n2w h+(n+n2w 0))%w)=Some ret) in End.
injection End as <-;rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity.
Qed.
End Qz3ff.
