From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0049 ProofBatch0033 ProofBatch0006 ProofBatch0020 ProofBatch0001 ProofBatch0042 ProofBatch0035 ProofBatch0050 ProofBatch0045 ProofBatch0032 ProofBatch0030 ProofBatch0027 ProofBatch0028 ProofBatch0059 ProofBatch0043 ProofBatch0036 ProofBatch0010 ProofBatch0026 ProofBatch0044 ProofBatch0039 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0031 ProofBatch0040 ProofBatch0023 ProofBatch0017 ProofBatch0046 ProofBatch0011 ProofBatch0041 ProofBatch0037 ProofBatch0014 ProofBatch0018 ProofBatch0053 ProofBatch0065 ProofBatch0064 ProofBatch0063 ProofBatch0055 ProofBatch0038 ProofBatch0034 ProofBatch0058 ProofBatch0056 ProofBatch0054 ProofBatch0061 ProofBatch0060 ProofBatch0052 ProofBatch0051 ProofBatch0022 ProofBatch0007 ProofBatch0009 ProofBatch0057 ProofBatch0019 ProofBatch0008 ProofBatch0048 ProofBatch0062.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz1380.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb82 Qzb83 Qzb44 Qzb6d Qzb58 Qz921 Qz400 Qz5f Qz3c8 Qz77 Qz3ce Qz37e Qzb42 Qz61 Qzb40 Qz387.
Import Qz1038 Qz1037 Qz909.
Theorem returning_witness_encoding_loop {F}(s t:state 64 F)hp sp frames live kinds:
mapped s ->guest_arenas s ->packed_walk s sp frames ->dv_pool s hp live kinds ->
indexed_walk_frames s frames hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(fill_encoding_loop,s)=(None,t) ->forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Frames Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local top_key)(panLang.Const(n2w 0)))rlp_walk,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(rlp_walk,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(byte_flow_sound rlp_walk eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(dv_encoding_row_framed (dec_clock s) u hp sp q rest live kinds M Arena Pack Pool Frames Layout Run)
as(after & ptr & next & Pa & Po & Fs & Grow & Old).
assert(Mu:mapped u)by(exact(mapped_preserved _ (dec_clock s) _ _ Run M)).
assert(Au:guest_arenas u)by(exact(walk_keeps_arenas (dec_clock s) u None M Arena Run Logic.I)).
assert(Lu:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(exact(walk_sponge_layout (dec_clock s) u (proj1 M) Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Low End Outside;rewrite(IH (clock u) Short u t next ptr after eq_refl Mu Au Pa Po Fs Lu E a Low ltac:(lia) Outside);exact(Old a Low End Outside).
Qed.
End Qz1380.

Module Qz1381.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Import Qz1a2 Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Import Qz43.
Theorem hashed_node_cache_miss_no_return {F} root(start s t:state 64 F) node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->has_word s(strlit "node")node ->
memory s node=panSem.Word(n2w 0) ->memory s(node+n2w 8)%w=panSem.Word(n2w 0) ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->False.
Proof.
intros M At Nd EmptyTag EmptyCache E;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
pose proof(node_field_value s node 8 (n2w 0) v Nd EmptyCache Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(guarded_returns entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:has_word entry(strlit "cached")(n2w 0))by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as <-.

lazymatch type of More with context[evaluate(Seq ?test (Seq ?call ?end_),_)]=>
destruct(returning_sequence test _ entry last ret eq_refl More)as(u & Test & Tail) end.
assert(N:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
lazymatch type of Test with context[if is_wf_shape _ _ then ?x else None]=>change (if is_wf_shape (structs entry) One then x else None) with (eval entry(leaf_field 0)) in Test end.
destruct(eval entry(leaf_field 0))as[val|]eqn:ReadTag;[|discriminate Test].
assert(V:val=ValWord(n2w 0))by(apply(node_field_value entry node 0 _ val N);[rewrite(proj1 WORD_ADD_0);exact EmptyTag|exact ReadTag]).
rewrite V in Test.
change(evaluate(Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)],entry)=(None,u))in Test.
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(extra.OPT_MMAP _ _)eqn:A;[|discriminate Test].
change(code entry)with(code s)in Test;rewrite C in Test;unfold lookup_code in Test;rewrite mpt_fail_lookup in Test.
destruct(_ && _)%bool;[|discriminate Test];destruct(clock entry=?0);[discriminate Test|];rewrite fix_clock_evaluate in Test.
lazymatch type of Test with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]z]eqn:B end;[destruct r|];try discriminate Test;eapply raise_no_return;exact B.
Qed.
End Qz1381.

Module Qz1382.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Theorem witness_fill_separated_word {F}(s t:state 64 F)hp live kinds node ret:
mapped s ->guest_arenas s ->dv_pool s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M Arena Pool In NonHash Lay Node Run.
pose proof Pool as(Hp & Blocks & Graph & Floor & _).
pose proof Arena as(p & fp & sp & (P & _) & _ & Cap & _);unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-.
pose proof(dv_pool_begin s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(returning_resumable_fill_walk _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) (reached_root _ _) Run)
as(fr & head & post & next & At & Loop & Stack & Next & Data & Cur & Child & Old & Exit & Ar & next' & Next' & Grow).
unfold heap_ptr_at in Next;rewrite Next in Next';injection Next' as <-.
pose proof(dv_pool_frame s head hp next live kinds Pool (proj1 Grow) Next Old)as PH.
assert(Frames:indexed_walk_frames head [fr] next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
pose proof(returning_witness_encoding_loop head post next fr [fr] live kinds (path_mapped _ _ _ _ M At) Ar Stack PH Frames
(reached_fill_sponge s head _ (proj1 M) At Lay) Loop)as Keep.
intros a A B C;rewrite Exit,(Keep a A ltac:(lia) C);exact(Old a B).
Qed.
End Qz1382.

Module Qz1383.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Import Qz1381 Qz1382 Qza32 Qz40a Qz356 Qz72 ProtectedGlobal Qz2a5.
Theorem witness_node_rlp_words {F} root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->guest_arenas s ->
dv_pool s hp live kinds ->live node ->
has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hp<=w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout Run.
pose proof Pool as(Hp & _);pose proof Arena as(h & fp & sp & (H & _) & _ & Cap & _);unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;change(w2n hp<=w2n heap_limit)in Cap.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd Run)as(ptr & len & -> & Arms).
destruct Arms as[(Mem & G & D)|(en & z & rv & Ent & N & Same & Miss & Fill & Mem & G & D)].
- exists ptr,len,hp;split;[reflexivity|split;[unfold heap_ptr_at;now rewrite G|split;[lia|split;[unfold keccak_scratch_layout in *;now rewrite G|intros;now rewrite Mem]]]].
- pose proof(path_mapped _ _ _ _ M Ent)as Me.
assert(Floor:allocated_through(w2n hp)(globals en))by(rewrite Same;exists hp;repeat first[assumption|split|lia]).
destruct(credit_check_sound _ (unrelated_heap_floor _) _ (fill_floor_sound _) _ fill_floor_checked en z _ Me Floor Fill Logic.I)as(next & Hn & Grow & Bound).
assert(Lay:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier)by(now rewrite Same).
assert(Tag:memory s node<>panSem.Word(n2w 0)).
{ intro T;rewrite Same in Miss;exact(hashed_node_cache_miss_no_return root start s t node _ M At Nd T Miss Run). }
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory z a=memory en a).
{ apply(witness_fill_separated_word en z hp live kinds node rv Me);try assumption;rewrite Same;assumption. }
exists ptr,len,next;split;[reflexivity|split;[unfold heap_ptr_at;now rewrite G|split;[lia|split]]].
+ unfold keccak_scratch_layout;rewrite G;destruct Lay as(St & Pad & A & P & H1 & H2).
split;[|split;[|auto]].
* rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) en z _ (proj1 Me) Fill);exact St.
* rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) en z _ (proj1 Me) Fill);exact Pad.
+ intros a A B C;rewrite Mem,(Keep a A B C),Same;reflexivity.
Qed.
End Qz1383.

Module Qz1384.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Import Qzd38 Qza2e Qz3fa Qz82e Qz191 Qza2f Qz2f9 Qz4d Qz402 Qz6a3 Qz40a Qza07 Qz89e Qz4c.
Theorem publish_digest_separated_word {F}(s t:state 64 F)a node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
a<>(node+n2w 24)%w ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len AwayNode S Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].

change(memory v a=memory s a);rewrite Away by exact AwayNode.
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.

Theorem allocate_digest_separated_word {F}(s t:state 64 F)a node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
a<>(node+n2w 24)%w ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair AwayNode S Base E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(publish_digest_separated_word en fin a node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len AwayNode S Base ltac:(pose proof(w2n_lt heap_limit);lia) Tail)as K.
change(memory fin a=memory s a);rewrite K;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz1384.

Module Qz1385.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Import Qzd38 Qza2e Qz3fa Qz82e Qz191 Qza2f Qz2f9 Qz4d Qz402 Qz6a3 Qz40a Qza07 Qz89e Qz4c.
Import Qz19d Qz778 Qz1383 Qz1384 Qzb55.
Theorem witness_uncached_digest_words {F}(root:prog 64)(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start node_hash_uncached s ->guest_arenas s ->dv_pool s hp live kinds ->
live node ->has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(witness_node_rlp_words root start en z hp live kinds node val M Enter Arena Pool In N Layout Run)as(ptr & len & next & -> & Hp & Grow & Scratch & First).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).

intros a Lo Hi Apart.
assert(Away:a<>(node+n2w 24)%w).
{ intros ->;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & Blocks & _);pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node)).
rewrite frame_slot_offset;pose proof(w2n_lt hp);lia. }
change(memory last a=memory en a).
rewrite(allocate_digest_separated_word after last a node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp (proj2 Grow) Na eq_refl Away Lo ltac:(lia) Tail).
exact(First a Lo Hi Apart).
Qed.
End Qz1385.

Module Qz1386.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Import Qzd38 Qza2e Qz3fa Qz82e Qz191 Qza2f Qz2f9 Qz4d Qz402 Qz6a3 Qz40a Qza07 Qz89e Qz4c.
Import Qz19d Qz778 Qz1383 Qz1384 Qzb55.
Import Qz1385 Qz30c.
Theorem witness_node_hash_words {F}root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(function_body guestFn_node_hash)s ->guest_arenas s ->dv_pool s hp live kinds ->
live node ->has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Lay E a A B C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity).
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(witness_uncached_digest_words root start en last hp live kinds node ret M Next Arena Pool In
ltac:(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd) Lay Run a A B C).
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;reflexivity.
Qed.
End Qz1386.

Module Qz1387.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz2ff Qz1037 Qz909 Qz1380 Qzb83 Qzb45.
Import Qz1381 Qz1382 Qza32 Qz40a Qz356 Qz72 ProtectedGlobal Qz2a5.
Definition digest_floor_calls:=add_arena_routine (add_arena_routine fill_floor_calls (strlit "_node_rlp_fill")) (strlit "node_rlp").
Local Example digest_floor_check:arena_check digest_floor_calls(function_body guestFn_node_hash)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_digest_allocation {F}(s t:state 64 F)low ret:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros M A R;assert(Env:@credit_env(allocated_through low) F digest_floor_calls).
{ unfold digest_floor_calls;apply extend_credit_env;[apply unrelated_heap_floor|];apply extend_credit_env;[apply unrelated_heap_floor|apply fill_floor_sound]. }
exact(credit_check_sound _ (unrelated_heap_floor low) _ Env _ digest_floor_check s t _ M A R Logic.I).
Qed.
End Qz1387.

Module Qz1388.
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
Import Qz3 Qz5 Qz17 Qz2ff Qz1 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz137f Qz1386 Qz1387.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem witness_root_separated_words {F}(s t:state 64 F)h hp node dst live kinds floor (keep:word 64->Prop) ret:
mapped s ->guest_arenas s ->dv_pool s hp live kinds ->(node=n2w 0 \/ live node) ->
has_word s(strlit "m")h ->memory s h=Word node ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
allocated_through floor(globals s) ->
(forall a,keep a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) /\w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp /\~live_node_cell live kinds a) ->
evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
allocated_through floor(globals t) /\forall a,keep a ->memory t a=memory s a.
Proof.
intros M Arena Pool Live Handle Root Out Fit Lay Alloc Sep E.
refine(returning_root_separated_copy s t dst ret (fun u=>allocated_through floor(globals u) /\forall a,keep a ->memory u a=memory s a)
(proj1 M) Out Fit _ _ (conj Alloc (fun _ _=>eq_refl)) E).
- intros before after Words G _ _ (A & Old);split;[now rewrite G|intros a K;rewrite Words by exact(proj1(Sep a K));exact(Old a K)].
- intros en fin value handle root At Hm R NZ N Same Run _.
unfold has_word in Handle,Hm;rewrite Handle in Hm;injection Hm as <-;rewrite Root in R;injection R as <-.
destruct Live as[Z|In];[contradiction|].
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M At)).
split.
+ apply(returning_digest_allocation en fin floor value Me);[rewrite Same;exact Alloc|exact Run].
+ intros a K;destruct(Sep a K)as(_ & A & B & C).
rewrite (witness_node_hash_words (function_body guestFn_mpt_root)s en fin hp live kinds node value M At
ltac:(rewrite Same;exact Arena) ltac:(rewrite Same;exact Pool) In N ltac:(rewrite Same;exact Lay) Run a A B C),Same;reflexivity.
Qed.
End Qz1388.

Module Qz1389.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17 Qz1 Qz5 Qz3 Qz162 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz1388 Qz1339 Qz12d4 Qz12f0 Qz124b Qz1249 Qz39b Qze1d Qze55 Qz1327 Qz9fd Qz67b Qz9f7 Qz63 Qzb55.
Open Scope N_scope.
Import Qz1233 Qz1235 Qz12dc Qz12c8 Qz1250 Qz31f Qz100d Qz7e Qz944 Qz945 Qz4b Qz4bf Qz2ff.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1389.

Module Qz138a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz2f4 Qz4b Qz400 Qz436 Qz1d Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz431 Qz435 Qz400 Qz437 Qz0 Qz5e2 Qz434.
Import Qz441 Qz62f Qz60f Qz5f Qz5f2 Qz5da Qz43c.
Local Definition root_mark(p:prog 64):=match p with
|Dec k _ (panLang.Load _ _) (Seq (If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash")
|_=>false end.
Example early_root_exclusion:forallb(excluded_entry root_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_root {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site root_mark early_calls a=true ->root_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_root_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
root_mark p=true ->reached Qz1d.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_root first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_root sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_root sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Local Example root_arena_exclusions:
forallb(excluded_entry root_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry root_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_root_resources {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start(function_body guestFn_mpt_root)s ->
guest_arenas s /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B U P R;split;[|exact(source_root_workspace start s (function_body guestFn_mpt_root) M B eq_refl R)].
destruct root_arena_exclusions as(A & I).
refine(paired_source_arena root_mark start s (function_body guestFn_mpt_root) 0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz138a.

Module Qz138b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17 Qz1 Qz5 Qz3 Qz162 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz1388 Qz1339 Qz12d4 Qz12f0 Qz124b Qz1249 Qz39b Qze1d Qze55 Qz1327 Qz9fd Qz67b Qz9f7 Qz63 Qzb55.
Open Scope N_scope.
Import Qz1233 Qz1235 Qz12dc Qz12c8 Qz1250 Qz31f Qz100d Qz7e Qz944 Qz945 Qz4b Qz4bf Qz2ff.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1389 Qz12d8 Qz12d9 Qz12da.
End Qz138b.

Module Qz138c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17 Qz1 Qz5 Qz3 Qz162 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz1388 Qz1339 Qz12d4 Qz12f0 Qz124b Qz1249 Qz39b Qze1d Qze55 Qz1327 Qz9fd Qz67b Qz9f7 Qz63 Qzb55.
Open Scope N_scope.
Import Qz1233 Qz1235 Qz12dc Qz12c8 Qz1250 Qz31f Qz100d Qz7e Qz944 Qz945 Qz4b Qz4bf Qz2ff.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1389 Qz12d8 Qz12d9 Qz12da.
Import Parameters.
Import Qz12c7 Qz138a Qz138b Qz1d Qz5f2 Qz60f Qz1a3.
End Qz138c.

Module Qz138d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1292 Qz1351 Qz1352 Qz134a Qz134e Qz1355 Qz12bf Qz1357 Qzfb8 Qz12da Qz12be Qz869 Qz5f2 Qz60f Qz436 Qz891 Qz97e Qz2f0 Qz890 Qzbff Qz1232.
Import Qz89f.
Import Qz1359 Qz135c Qz12c2 Qz9fd Qz31c.
Import Qz135d Qz135e Qz135f Qz12d7 Qz1235 Qzea6 Qz162 Qz1327 Qz12d4 Qz12f0 Qz124b Qz4b Qz1269 Qze1d.
Import Qzd6c.
Import Qz2ff.
Theorem account_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en account_digest_site caller ->Qz7e.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root(n2w 1)live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path))as Time.
destruct(account_tail_from_constructor_history start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(account_operation_from_prior_items start en s caller cache roots upper h out(n2w 1) _ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz1292.account_checked)Path);exact Handle).
destruct(account_digest_opens_rows en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp & root & live & kinds & Arg & G & Ns & Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz138d.

Module Qz138e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1292 Qz1351 Qz1352 Qz134a Qz134e Qz1355 Qz12bf Qz1357 Qzfb8 Qz12da Qz12be Qz869 Qz5f2 Qz60f Qz436 Qz891 Qz97e Qz2f0 Qz890 Qzbff Qz1232.
Import Qz89f.
Import Qz1359 Qz135c Qz12c2 Qz9fd Qz31c.
Import Qz135d Qz135e Qz135f Qz12d7 Qz1235 Qzea6 Qz162 Qz1327 Qz12d4 Qz12f0 Qz124b Qz4b Qz1269 Qze1d.
Import Qzd6c.
Import Qz137e Qz137a Qz129e Qz129c Qz1367 Qz138c Qz138d Qz1250.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[ProofBatch0065.Qz137a.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.
Import Qz2ff.
Theorem replay_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect p args ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en p caller ->calls_here p(strlit "mpt_root")args ->Qz7e.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root sec live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct(storage_digest_with_prior_pair start en caller ws cache lo hi cache roots upper protect U ltac:(lia) ltac:(lia) M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)
as(h & hp & out & root & live & kinds & H & G & Ns & Away).
pose proof(lreach_code _ _ _ _ (proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0065.Qz135f.root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(has_word caller(strlit "mpt")w)in Ev;unfold has_word in Ev,H;rewrite H in Ev;injection Ev as <-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row (proj1(truncate_row_frame body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold has_word in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(account_digest_from_prior_history start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)
as(h & hp & out & root & live & kinds & Arg & G & Ns & Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz138e.

Module Qz138f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17 Qz1 Qz5 Qz3 Qz162 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz1388 Qz1339 Qz12d4 Qz12f0 Qz124b Qz1249 Qz39b Qze1d Qze55 Qz1327 Qz9fd Qz67b Qz9f7 Qz63 Qzb55.
Open Scope N_scope.
Theorem witness_root_preserves_row {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:
mapped s ->guest_arenas s ->witness_path_graph_at s h hp out root sec live kinds ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
allocated_through(w2n fence)(globals s) ->truncate_row s fence row ->
w2n sponge_frontier<=w2n(table_address row) ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp row x) ->
(forall b n a,instance_segments row b n ->contained_word b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->
evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n fence)(globals t) /\truncate_row t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp & _ & _ & _ & _ & _ & Blocks & Floor & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool s hp live kinds)by(apply dv_pool_memory;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top & Top & Bound & _);unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
set(keep:=fun a=>exists b n,instance_segments row b n /\contained_word b n a).
destruct(witness_root_separated_words s t h hp root dst live kinds (w2n fence) keep ret M Arena Pool Live H Root Out Fit Lay Alloc
ltac:(intros a(b & n & Seg & Cell);destruct(replay_segment_interval s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(cache_segment_outside_live s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]]) E)as(Final & Words).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
split;[exact Final|apply(truncate_row_segments s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End Qz138f.

Module Qz1390.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17 Qz1 Qz5 Qz3 Qz162 Qz1037 Qz909 Qz5f Qz400 Qz436 Qz40a Qz1388 Qz1339 Qz12d4 Qz12f0 Qz124b Qz1249 Qz39b Qze1d Qze55 Qz1327 Qz9fd Qz67b Qz9f7 Qz63 Qzb55.
Open Scope N_scope.
Import Qz138f Qz12d7 Qz130c Qz12d8 Qz1323 Qz100d Qz31f Qz7e Qz2ff.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1316 Qz12d6 Qz1228 Qz12da.
Import Qz1389 Qz12dc Qz12d9 Qz138b Qz1250 Qz12c8 Qz1235 Qz130e.
Import Qz4b.
Theorem replay_digest_resident_frame {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:
mapped en ->has_word en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
placed_lexical_buffer en(strlit "out")32(w2n upper) ->allocated_through(w2n upper)(globals en) ->w2n sponge_frontier<=hi ->hi<=w2n cache ->
lreach replay en after_root_table gate ->has_word gate(strlit "new_roots")roots ->lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->
Qz7e.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
evaluate(function_body guestFn_mpt_root,body)=(Some(panSem.Return ret),t) ->
(forall q st,lreach after_root_table gate q st ->clock t<clock st ->replay_table_pair cache roots(old_cache_words cache)st) ->
guest_arenas body ->keccak_scratch_layout body sponge_state_address sponge_pad_address sponge_frontier ->
(exists h hp scratch root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp scratch root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall x,replay_trie_cells body h hp root sec live kinds x ->table_cell_away hp row x) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound t /\replay_registry_interval en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout (h & hp & scratch & root & sec & live & kinds & Handle & Graph & Nodes & Cells) (Alloc & a & b & A & B & X & Y & R & Q & Apart & P) (Reg & Old).
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(replay_root_table_destination en gate caller cache roots external (old_cache_words cache)(clock t)p args (function_body guestFn_mpt_root) ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst & _ & Out & Fit & Away).
destruct Alloc as(top & Pt & Grow & Cap);pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as <-.
split.
- assert(Keep:forall row,truncate_row caller bound row ->(table_address row=cache \/table_address row=roots) ->allocated_through(w2n bound)(globals t) /\truncate_row t bound row).
{ intros row Row Tag;pose proof(truncate_row_frame caller body bound row eq_refl Row)as Rb.
eapply(witness_root_preserves_row body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _ (cache_heap_advance body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(root_table_local gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next & First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(replay_root_buffer en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr & ex & Field & Addr & Fresh & Extent).
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 Qz1389.root_lookup)eq_refl Field)as(actual & _ & Ev & Local).
rewrite Addr in Ev;injection Ev as <-;unfold has_word in Out,Local;rewrite Out in Local;injection Local as <-.
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool body hp live kinds)by(apply dv_pool_memory;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top & Hreg & Bound & _);rewrite Hg in Hreg;injection Hreg as <-.
destruct(witness_root_separated_words body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a /\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt heap_limit);lia)
Layout Reg ltac:(intros w(L & U);split;[left;lia|split;[lia|split;[lia|intros(n & In & Offset);specialize(Nodes n In);lia]]]) Run)as(Next & W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End Qz1390.

Module Qz1391.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1307 Qz1309 Qz130d Qz130c Qz130b Qz100e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz130e.
Import Qz1360 Qz1364 Qz1376 Qzea6 Qz129e Qz1367 Qz1293 Qz1292 Qz126f Qz129b Qz1377 Qz126d Qz1316 Qz5f2 Qz60f Qz436 Qz891 Qz2f0 Qz97e Qz869 Qz89f.
Import Qz138e Qz1390 Qz1323 Qz138a Qz12c8 Qz1250 Qz135f Qzbff Qz1a2.
Import Qz12c7.
Theorem replay_digest_from_prior_calls {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->Qz7e.entry_call caller(strlit "mpt_root")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach after_root_table gate q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound last /\replay_registry_interval en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ First (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>after_cache_copy ->lreach replay en q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(replay_suffix_at en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=hi)by(intros out H;specialize(Hash out H);unfold key_workspace_end;lia).
assert(Items:forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists r,has_word x(strlit "sw")(table_address r) /\reusable_instance_ready x cache r /\table_bytes r=20).
{ intros x Item When;destruct(Prior account_cache_item x ltac:(discriminate) ltac:(discriminate) Item ltac:(lia))as(_ & Words).
destruct(replay_item_from_interval en x cache upper bs row storage hi _ (path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor (or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en account_constructor x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior account_constructor x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en storage_handle_binding x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior storage_handle_binding x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C;pose proof Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0065.Qz135f.root_decl Lookup)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(reached_root_resources start _ M B P S Act)as(Arena & Lay).
pose proof(replay_digest_from_prior_history start en caller cache roots upper ws lo hi(old_cache_words cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>replay_cache_local copied s cache account_tail Cache(fixed_binding_tail _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate) Path))
(root_table_local gate caller roots p Roots At) (fun out H=>N.le_trans _ hi (w2n cache) (Below out H)ltac:(lia))Order (fun ptr H=>N.le_trans _ hi (w2n cache) (Nib ptr H)ltac:(lia))
Items Constructor Storage All Here Enter)as Graph.
exact(replay_digest_resident_frame en gate caller last cache roots upper external hi bound p args ls rt ret (path_mapped _ _ _ _ M En)External Gap Order Placed
ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ First Second)Roots At Here Enter Run (fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End Qz1391.

Module Qz1392.
Import Qz101c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1315 Qz129c Qz1316 Qz1317.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1318 Qz130b.
Theorem storage_tables_on_pass_before {F}(en u:state 64 F)cache roots protect buf cut:
mapped en ->lreach replay en storage_pass_loop u ->has_word u(strlit "vbuf")buf ->w2n buf+96<=w2n heap_limit ->
bounded_replay_tables cache roots protect buf u ->
(forall p args,calls_here p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach storage_pass_loop u p st ->bounded_replay_tables cache roots protect buf st ->Qz7e.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->bounded_replay_tables cache roots protect buf t) ->
forall q caller,lreach storage_pass_loop u q caller ->cut<=clock caller ->bounded_replay_tables cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->bounded_replay_tables cache roots protect buf st).
apply(monotone_returning_calls storage_pass_loop u P storage_pass_calls ProofBatch0065.Qz1318.checked_storage_calls);[intros a b E Time Before Active;exact(bounded_tables_frame _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Ms.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(bounded_tables_frame _ _ _ _ s t);
[exact(ProofBatch0063.Qz123a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(storage_buffer_writer f)eqn:Encoder.
{ assert(HereBuf:has_word s(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop u p s (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked))) At);exact Buf. }
destruct(storage_buffer_writes_above en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold storage_pass_calls in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(returning_replay_allocation s t (strlit "alloc") vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(bounded_older_frame _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(storage_copy_above_buffer u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End Qz1392.

Module Qz1393.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1315 Qz1316 Qz1318 Qz129c Qz129e Qz1319 Qz126c Qz31c Qz12db Qz4d1 Qz101c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1392.
Theorem storage_encoding_from_prior_setters {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en after_root_table u ->lreach after_root_table u p caller ->
storage_buffer_writer f=true ->calls_here p f args ->Qz7e.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
(forall fence q args,calls_here q(strlit "mpt_set")args ->
forall st callee vars result val last,lreach after_root_table u q st ->bounded_replay_tables cache roots protect fence st ->Qz7e.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->bounded_replay_tables cache roots protect fence last) ->
replay_table_pair cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)as Route.
assert(Mark:replay_value_encoding p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(storage_encoder_buffer_origin u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(path_code _ _ (proj1 M) _ _(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(heap_ptr_at s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(bound_replay_tables cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:allocated_through(w2n hp)(globals beg)).
{ exists(heap_next hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:bounded_replay_tables cache roots protect hp beg)
by(exact(bounded_older_frame _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:has_word beg(strlit "vbuf")hp)by(unfold beg,has_word;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:bounded_replay_tables cache roots protect hp caller).
{ eapply(storage_tables_on_pass_before en beg cache roots protect hp (clock caller) M(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Visit)Buf ltac:(lia) Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Visit Path) Current In Exec Time). }
assert(Local:has_word caller(strlit "vbuf")hp)by(unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop beg p caller (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked))) Tail);exact Buf).
destruct(storage_buffer_writes_above en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia) Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(bounded_tables_owned _ _ _ hp).
apply(bounded_older_frame _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qz1393.

Module Qz1394.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz130e Qz1307 Qz1325 Qz131b Qz131f Qz12ed Qz130c Qz1313 Qz131c Qz12d2 Qzea6 Qz97e Qz2f0 Qz5f2 Qz60f Qz436 Qz891 Qz1233 Qz130b Qz51 Qz130f.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz101c Qz131a Qz1315 Qz1316.
Import Qz1378 Qz1391 Qz1393 Qz869 Qz12c8.
Theorem replay_sources_and_tables_verified {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->truncate_row en cache row ->table_bytes row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n upper ->
checked_live_saved_pairs start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "new_roots")roots /\replay_tables_and_source en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(initialized_replay_pair en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & gate & roots & Copy & New & Cache & Roots & Order & Mg & Init & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2).
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge & _ & _ & Nibble & _).
assert(Enough:112<=hi)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
assert(Alloc:allocated_through(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(scoped_optional_account_frame_on_return false start en fin upper hi 0 outcome M B Constants P S En Whole
(N.le_0_l _) Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold has_word;rewrite(lreach_lkeep (strlit "new_roots")after_root_table gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(returning_calls_with_history after_root_table gate (replay_tables_and_source en cache roots upper hi) replay_call_family(proj1 ProofBatch0065.Qz130c.pair_sites_checked) _ _ _ q caller Tail).
- intros a b Frame (Tables & Old);split;[exact(replay_pair_frame _ _ _ a b Frame Tables)|].
exact(replay_registry_interval_frame en a b upper hi(f_equal (@memory_globals F) Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(replay_table_step_from_history start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim (proj1 Row)
Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Site)as All.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in *;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach after_root_table gate q x ->calls_here q(strlit "mpt_set")operands ->
Qz7e.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->
clock t<=clock final ->bounded_replay_tables cache roots(old_cache_words cache)fence x ->replay_registry_interval en upper hi x ->
bounded_replay_tables cache roots(old_cache_words cache)fence final /\replay_registry_interval en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(replay_setter_from_prior_calls start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia) Visit Call In Body (fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables & Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run (N.le_refl _) (bound_replay_tables _ _ _ hp s Ptr Tables)Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(replay_digest_from_prior_calls start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History (bound_replay_tables _ _ _ hp s Ptr Tables) Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
split.
+ destruct(storage_buffer_writer f)eqn:Enc.
{ apply(storage_encoding_from_prior_setters en gate s t cache roots(old_cache_words cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run (fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in *;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia) Cur (proj2(History q0 x Visit Time)))). }
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
exact(replay_pair_frame _ _ _ s t(ProofBatch0063.Qz123a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)Tables). }
destruct(replay_allocators f)eqn:Allocates;[exact(replay_pair_alloc s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(replay_other_pair_frames start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia) Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run (fun q x V Lt=>proj1(History q x V Lt))).
{ unfold replay_buffer_or_trie,storage_buffer_writer in *;cbn[List.map existsb]in *;repeat rewrite Bool.orb_false_iff in *;intuition congruence. }
unfold remaining_pair_writer;rewrite Family,Read,Allocates,IsSet;reflexivity.
+ refine(replay_interval_at_call start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _) ltac:(lia) Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold replay_registry_writers in Writer;apply existsb_exists in Writer as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(replay_suffix_interval en copied gate cache hi Me H Lim E1 E2)as((top & Ptr & Grow & Cap) & Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End Qz1394.

Module Qz1395.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz130e Qz1309 Qz1158 Qz131f Qz97e Qz2f0 Qz5f2 Qz60f Qz436 Qzea6 Qz1233.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz130c Qz1316 Qz12d9.
Import Qz12c8.
Import Qz12e3.
Import Qz1394 Qz1378 Qz1391 Qz1307 Qz1324 Qz869 Qz944 Qz945.
Theorem prepared_replay_history {F}(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
has_word en(strlit "out")upper ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->block_before_output start en upper ws lo hi bs storage ->
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap (_ & Low & Sp & Hi & Older & Ws & Layout & Bs & BsFit & (top & row & Hp & Slot & Row & Size) & Sw & Ready & Width & Floor).
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->exists r,has_word caller(strlit "new_roots")r /\replay_tables_and_source en cache r upper hi caller).
{ intros q caller D E Path;exact(replay_sources_and_tables_verified start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia) Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate) ltac:(destruct Item as[->| ->];discriminate)At)as(r & _ & _ & Interval).
destruct(replay_item_from_interval en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,trie_writer f ->calls_here p f args ->lreach replay en p caller ->
Qz7e.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
exists roots,has_word caller(strlit "new_roots")roots /\
(bounded_replay_tables cache roots(old_cache_words cache)fence caller -> bounded_replay_tables cache roots(old_cache_words cache)fence t) /\replay_registry_interval en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>after_cache_copy)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(initialized_replay_pair en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied & gate & roots & Copy & New & Cache & Roots & Order & _ & _ & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2);pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach after_root_table gate q st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st V;destruct(replay_suffix_excludes_constructors gate st q V)as(D & E).
destruct(All q st D E(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin V))as(r & Actual & Own).
pose proof(root_table_local gate st roots q Roots V)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact Own. }
destruct(Every _ _ Tail)as(Pair & Reg).
assert(Keep:forall b,bounded_replay_tables cache roots(old_cache_words cache)b caller ->bounded_replay_tables cache roots(old_cache_words cache)b t /\replay_registry_interval en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(replay_setter_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(replay_digest_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia) External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(root_table_local gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp & a & b & Ptr & _);exact(proj2(Keep hp(bound_replay_tables _ _ _ hp caller Ptr Pair))). }
split.
+ intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)Enter Run)as(r & Actual & Keep & _).
pose proof(root_table_local gate caller roots p Roots At)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact(Keep Tables).
+ intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:evm_quiet_fn f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return caller t f args pc ls rt status (lreach_code _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret & ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r & _ & _ & (hp & Pt & Grow & Limit) & Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End Qz1395.

Module Qz1396.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1354 Qz124a Qz1349 Qz1332 Qz132f Qz1291 Qz126f Qz1333 Qz1292 Qz1293 Qz126d Qz101c Qz93e Qz5f2 Qz60f Qz436 Qz891 Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qze1d Qz89f Qz5e3 Qz43b Qz43c Qz434 Qz100e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem normal_joint_insert_block {F}(start en s t:state 64 F)cache h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
key_workspace_end out<=w2n cache ->owned_cache_graph s cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)) ->
has_word s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->owned_cache_graph t cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart) Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qz1291.binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.Qz1291.binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
destruct(allocated_account_contents s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv
(path_code _ _ (proj1 M) _ _ Actual) Lim Al Addr Size Row G Paths Apart ltac:(unfold key_workspace_end in Early;lia) Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & Graph & Zone & Sep & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
apply(owned_cache_graph_frame endstate);[reflexivity|].
exact(account_insert_call_joint start caller endstate cache h (heap_next hp(n2w 128))out root sec row live kinds addr buf len hp bytes
M B (reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Site)) Ah Ap An Width Value Addr Size
(truncate_row_frame z caller _ _ eq_refl Ready) Graph Zone Sep Early SetRun).
Qed.


Theorem first_account_loop_insertions {F}(start en u:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en account_cache_loop u ->key_workspace_end out<=w2n cache ->
has_word u(strlit "state_mpt")h ->
forall p,account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter account_alloc(subs account_cache_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in (List.filter account_alloc(subs account_cache_loop))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:has_word s(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_cache_loop u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(normal_joint_insert_block start en s t);[exact M|exact B|exact En|exact(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End Qz1396.

Module Qz1397.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz134d Qz1332 Qz1292 Qz1293 Qz132f Qz1330 Qzea6 Qz131e Qz132d Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz89f Qz1a2.
Import Qz1233 Qz131f Qz131b Qz131d Qz97e Qz2f0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem account_tail_from_trie_frames {F}(start en s:state 64 F)cache ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->
exists h out,has_word s(strlit "state_mpt")h /\has_word s(strlit "cache")cache /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
owned_cache_graph s cache h out(n2w 1)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(account_tail_parent en s Visit)as(caller & Earlier & Edge).
pose proof(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia) Layout Source Tables Trie)as Writers.
assert(A:allocated_through(w2n ws)(globals en))by(exists cache;unfold heap_ptr_at in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n sponge_frontier)with 2701132496 in Room.
pose proof(replay_registry_frames_at_initialized_entry start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia) Layout Hi A Writers)as Calls.
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
pose proof(replay_registry_at_constructor en caller ws hi account_constructor args (path_code _ _ (proj1 M) _ _ Outer)A Calls(lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs & row & Row & Size & Bs & Slot & Items).
destruct(replay_pair_from_trie_frames start en caller cache row bs ws lo hi account_constructor M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia) Items Tables ltac:(discriminate) ltac:(discriminate)Earlier)
as(roots & Cache & Roots & Wide & Pair).
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:Qz7e.entry_call caller _ _ ?pc ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
destruct(constructor_opens_cache_graph start en caller t cache roots (old_cache_words cache) account_constructor args pc ls rt ret ws cache lo hi
M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair (lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl) Enter Run)as(h & out & -> & Hash & Own) end.
exists h,out;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split];
[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(owned_cache_graph_frame u);[reflexivity|exact Own]]].
Qed.
End Qz1397.

Module Qz1398.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz134d Qz1332 Qz1292 Qz1293 Qz1330 Qzea6 Qz131e Qz132d Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz89f Qz1a2.
Import Qz1233 Qz131f Qz131b Qz131d Qz97e Qz2f0.
Import Qz1396 Qz1336 Qz1335 Qz1291 Qz1333 Qz12d4 Qz1327 Qz132f Qz101c Qz93e Qz124a Qz1397.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz124b Qz90e.
Theorem reached_account_cache_packets {F}(start en s caller:state 64 F)cache ws lo hi h out:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
lreach account_tail s account_table_site caller ->account_loop_graph caller h out(n2w 1) ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)
as(handle & buf & Handle & Cache & Hash & Init).
unfold has_word in Handle;rewrite H in Handle;injection Handle as <-.
destruct Layout as(Low & _ & _ & Nibs & HashRoom & _).
assert(Early:key_workspace_end buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold key_workspace_end;lia).
destruct Source as(bs & table & Ready & Size & Bsp & Slot & Items).
assert(Block:forall u,lreach account_tail s account_cache_loop u ->forall p,Qz126d.account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h buf(n2w 1)(OutsideInterval(key_workspace_end buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(first_account_loop_insertions start en u cache h buf(n2w 1) M B En (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Tail Loop)Early).
unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_tail s account_cache_loop u ltac:(vm_compute;reflexivity) Loop);exact H. }
destruct(cache_packet_at_loop_site start en s caller cache h buf(n2w 1) M B Constants P S En Tail Cache ltac:(lia)
ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia) Items Init Block Site)
as(top & root & live & kinds & row & Tab & G & Paths & Row & Apart).
destruct Prev as(prior & r & ns & ks & Prev & _).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as <-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End Qz1398.

Module Qz1399.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz134d Qz1332 Qz1292 Qz1293 Qz1330 Qzea6 Qz131e Qz132d Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz89f Qz1a2.
Import Qz1233 Qz131f Qz131b Qz131d Qz97e Qz2f0.
Import Qz1396 Qz1336 Qz1335 Qz1291 Qz1333 Qz12d4 Qz1327 Qz132f Qz101c Qz93e Qz124a Qz1397.
Import Qz1398 Qz12a8 Qz12b1 Qz131c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_trie_entry_data {F}(start:state 64 F):Prop:=forall en,reached Qz1d.entry_call start replay en ->
exists ws cache lo hi,w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\heap_ptr_at en cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
w2n ws+8<=w2n cache /\hi<=w2n ws /\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\registered_witness_layout start en ws lo hi /\
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Theorem account_replay_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
replay_trie_entry_data start ->replay_entry_writers start /\replay_account_packets start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia) Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exact(reached_account_cache_packets start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End Qz1399.

Module Qz139a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12dc Qz126e Qz12c8 Qz100e Qz101c Qz101b Qz93e Qz129d Qz316 Qz17 Qze15 Qz2f9.
Import Qz4d1.
Import Qz10c6 Qz12de Qz12df Qzcdb Qz1072 Qz12e1 Qz10cd Qz191 Qz12dd Qzc7e Qz12e0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12e2 Qz12e4 Qz12e3 Qz12e5.
Import SourceSemantics.
Import Qz22 Qz12f6 Qz12f3 Qz12f4 Qz1306 Qz112e Qz1a2 Qz437 Qzd46 Qz5f2 Qz60f.
Local Opaque guestAst.
Theorem ordered_replay_from_beacon {F}(start entry:state 64 F):
mapped start ->reached Qz1d.entry_call start replay entry ->
(forall b sys,reached Qz1d.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b) ->
(forall b,reached Qz1d.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)replay_block_calls) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached Qz1d.entry_call start beacon_call_site b ->forall p,block_index_assignment p=true ->
lexical_frame beacon_call_site b(ordered_live_replay_block start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[block_index_assignment];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
exact(bal_index_ordered_layout start s t _ r E(ordered_replay_frame start (state_frame s)s eq_refl Own)). }
destruct(reached_replay_layout_origin start entry(ordered_live_replay_block start) M Visit
(fun b sys At Path=>ordered_replay_frame start b (state_frame b) eq_refl(Seed b sys At Path)) Assign Calls)
as(before & upper & Layout & H & Out & Hp & Mem & D & B & G & Grow & Cap).
destruct(proj1(ordered_replay_frame start (state_frame before)before eq_refl Layout))as(top & ws & lo & hi & bs & storage & Old & Fields).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
exact(prepared_entry_from_allocation start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.

Theorem initialized_layout_from_ordered_calls input ctxt s0 k entry:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_compute_state_root)entry ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
(forall b,reached Qz1d.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Seed:forall b sys,reached Qz1d.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b).
{ intros b sys At First;destruct(initialized_ordered_replay_block input ctxt s0 k sys 0 D (reached_trans _ _ _ _ _ _ At First)(N.le_0_l _)U P)
as(b' & hp & ws & lo & hi & bs & storage & At' & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as ->.
exact(ordered_block_from_layout start b' hp ws lo hi bs storage H Layout O). }
apply(ordered_replay_from_beacon start entry M Visit Seed).
exact(fun b At=>ordered_block_frames start b M(declaration_base _ _ _ D)U P At(Calls b At)).
Qed.
End Qz139a.

Module Qz139b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz134d Qz1332 Qz1292 Qz1293 Qz1330 Qzea6 Qz131e Qz132d Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz89f Qz1a2.
Import Qz1233 Qz131f Qz131b Qz131d Qz97e Qz2f0.
Import Qz1396 Qz1336 Qz1335 Qz1291 Qz1333 Qz12d4 Qz1327 Qz132f Qz101c Qz93e Qz124a Qz1397.
Import Qz1398 Qz12a8 Qz12b1 Qz131c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1399 Qz135e Qz1352 Qz137a Qz1037 Qz129e Qz124b Qz4b Qz1388 Qz12c3 Qz1335 Qz132f Qz1397 Qz1292 Qz1291 Qz869 Qz12d5.
Import Qz1249.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[ProofBatch0065.Qz137a.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.

Theorem replay_live_digest_pool {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->
forall node h en site caller args,reached Qz1d.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(account_replay_from_entry_data start M B Constants P S Entry)as(Writers & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(Graph:witness_path_graph caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct Case as[(_ & Local)|(Bad & _)];[|discriminate Bad].
destruct(storage_digest_has_graph start en caller M B P S Sites Registry Outer At)as(g & hp & out & root & live & kinds & H & G).
unfold has_word in Local,H;rewrite H in Local;injection Local as <-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad & _)|(_ & Local)];[discriminate Bad|].
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
destruct(Entry en Outer)as(ws & cache & lo & hi & Floor & Space & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)
as(g & out & H & _ & _ & hp & row & root & live & kinds & _ & _ & _ & G & Paths & _).
assert(Id:g=h)by(unfold has_word in Local,H;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz1292.account_checked)Path),H in Local;now injection Local);subst g.
destruct(account_frames_from_packets start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain & Opt).
destruct(account_tail_preservers start en s h out(n2w 1) M B Outer Visit H Plain Opt)as(Atomic & Bind).
assert(Same:forall a b:state 64 F,state_frame b=state_frame a ->account_loop_graph a h out(n2w 1) ->account_loop_graph b h out(n2w 1)).
{ intros a b E;change(account_loop_graph(state_frame a)h out(n2w 1) ->account_loop_graph(state_frame b)h out(n2w 1));now rewrite E. }
assert(Init:account_loop_graph s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(account_replay_at_operation s caller _ _ Same Atomic Bind Init Path Mark)as(endhp & r & l & k & Graph & _).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp & out & root & sec & live & kinds & H & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Valid & _).
rewrite Cell in Root;injection Root as <-.
exists hp,live,kinds;split;[apply dv_pool_memory;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End Qz139b.

Module Qz139c.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qz1399 Qz1335 Qz131e Qz97e Qz2f0 Qz5f2 Qz60f Qz12c3 Qz12b8 Qz1377 Qz1d Qz17 Qz869 Qz8cd Qz865.
Open Scope N_scope.
Theorem replay_setters_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->witness_setters_owned start.
Proof.
intros M B Constants Driver Data.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M)Driver))as(P & S).
destruct(account_replay_from_entry_data start M B Constants P S Data)as(Entry & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Entry)as Registry.
pose proof(account_frames_from_packets start M B Constants P S Driver Packets)as Accounts.
exact(replay_setters_from_storage_passes start M B P S Registry (checked_storage_deletion_frames start M B Driver)
(account_publications_from_loop start M B P S Registry Accounts)).
Qed.
End Qz139c.

Module Qz139d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12dc Qz126e Qz12c8 Qz100e Qz101c Qz101b Qz93e Qz129d Qz316 Qz17 Qze15 Qz2f9.
Import Qz4d1.
Import Qz10c6 Qz12de Qz12df Qzcdb Qz1072 Qz12e1 Qz10cd Qz191 Qz12dd Qzc7e Qz12e0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12e2 Qz12e4 Qz12e3 Qz12e5.
Import SourceSemantics.
Import Qz22 Qz12f6 Qz12f3 Qz12f4 Qz1306 Qz112e Qz1a2 Qz437 Qzd46 Qz5f2 Qz60f.
Local Opaque guestAst.
Import Qz1395 Qz1399 Qz139a Qz869 Qz2f0 Qz97e Qz865.
Theorem initialized_replay_data_from_block_writers input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz1d.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
replay_trie_entry_data start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
destruct(initialized_layout_from_ordered_calls input ctxt s0 k en D En P S Writers)as(ws & lo & hi & bs & storage & upper & cache & Hp & Al & Cap & Out & Buf & Gap & Prepared).
pose proof Prepared as(_ & Low & Sp & Hi & Older & Ws & Layout & _).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(prepared_replay_history start en cache upper bs storage ws lo hi M B(installed_root_constants input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End Qz139d.

Module Qz139e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12dc Qz126e Qz12c8 Qz100e Qz101c Qz101b Qz93e Qz129d Qz316 Qz17 Qze15 Qz2f9.
Import Qz4d1.
Import Qz10c6 Qz12de Qz12df Qzcdb Qz1072 Qz12e1 Qz10cd Qz191 Qz12dd Qzc7e Qz12e0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12e2 Qz12e4 Qz12e3 Qz12e5.
Import SourceSemantics.
Import Qz22 Qz12f6 Qz12f3 Qz12f4 Qz1306 Qz112e Qz1a2 Qz437 Qzd46 Qz5f2 Qz60f.
Local Opaque guestAst.
Import Qz1395 Qz1399 Qz139a Qz869 Qz2f0 Qz97e Qz865.
Import Qz139b Qz139c Qz8cd Qz1037 Qz139d.
Theorem initialized_replay_ownership input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz1d.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
witness_setters_owned start /\forall node h en site caller args,reached Qz1d.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros D start Sites Writers.
pose proof(initialized_replay_data_from_block_writers input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
split;[exact(replay_setters_from_entry_data start M B (installed_root_constants input ctxt s0 k D)Sites Entry)|
exact(replay_live_digest_pool start M B (installed_root_constants input ctxt s0 k D)P S Sites Entry)].
Qed.
End Qz139e.

Module Qz139f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f5 Qz352 Qz461 Qz466 Qz1097 Qz2f4 Qz45b Qz45f Qz51 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz31f Qz12c7 Qz1a2 Qz90 Qz1 Qz2ff Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.






Definition cont_stable:=keeps_key(strlit "cur_cont")leaves_active.
Fixpoint open_callee (fuel:nat) f:bool:=
if bool_decide(f=strlit "frame_open") then true else if leaves_active f then true else
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>invariant_check cont_stable(open_callee d)b|None=>false end end.




Definition opened_record {F} root(start:state 64 F) rec:=exists en t v,
reached root start(function_body guestFn_frame_open)en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return v),t) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).

Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=guest_table.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->opened_record root start rec.













End Origins.

Import extra.
Import Qz45d.
End Qz139f.

Module Qz13a0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz45c Qz45d Qz2f5 Qz352 Qz1bf Qz251 Qz2dd Qz250 Qz1c2 Qz1c5 Qz5 Qz3 Qz7e Qz19d Qz50 Qz90 Qzc Qz10 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




Lemma ordinary_dispatch_pointer {F}(s z:state 64 F)(b:word 8) result:
code s=guest_table ->has_word s(strlit "op")(w2w b:word 64) ->activation_opcode(w2n b)=false ->
evaluate(dispatcher,s)=(result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C Arg Ordinary Run.
destruct(dispatch_launch_leaf s (w2n b)(w2n_lt b) Arg)as(n & leaf & Route & Same & [Bad|(Keeps & _)]).
- congruence.
- rewrite Same in Run;exact(run_keeps_key _ _ (proj2 active_writer_table)(leaf,s) C Keeps result z Run).
Qed.
End Qz13a0.

Module Qz13a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz1d Qz199 Qzf3b Qze01 Qz260 Qz3c Qz1c1 Qz3a5 Qz390 Qze7c Qz469 Qzf3c Qzf3d Qz22 Qz60f Qz5f2 Qz2ff Qz9d6 Qz5f Qz2f7 Qz17.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf3e Qzf3a Qz455 Qz63 Qz49 Qz7f.
Lemma empty_restore {F}(s t:state 64 F)ret:
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(restore_body,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq restore_loop (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold restore_loop in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in *.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(journal_guard_live s w G n)as(snap & size & L & Q & Less).
unfold has_word in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as <-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma empty_restore_argument {F}(s t:state 64 F) arg:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).

assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(empty_restore en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma empty_epilogue_state {F}(s t:state 64 F):
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Qz455.epilogue_call,s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End)end.
assert(Same:state_frame mid=state_frame en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(empty_restore_argument en mid (gas_load(strlit "cur_cont")24) C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qz13a1.

Module Qz13a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Lemma finish_route_reaches_epilogue {F}(iter site mid:state 64 F):
follows_route finish_edges frame_iteration iter finish_invocation site ->
evaluate(frame_step_select,before_selection iter)=(None,mid) ->
reached frame_iteration iter Qz455.epilogue_call mid.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & u & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & p & [= <-] & E4 & _) Step.
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Eval)];[discriminate Bad|].
change(evaluate(frame_step_select,before_selection iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End Qz13a2.

Module Qz13a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz34d Qzdb Qz7f Qz17 Qze5 Qz150 Qz449 Qz44e Qz2cd Qz2e4 Qz2e3 Qz479 Qz2be Qz47c Qzda.
Open Scope N_scope.

Import Qz950 Qz4ea Qz2ce Qz951.
Inductive nested_frames : word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:=
| single_frame ev root:frame_record ev ->w2n root+104<=w2n ev ->nested_frames root [] [(ev,root)]
| allocated_child root stack parent prev tail child rec:
nested_frames root stack ((parent,prev)::tail) ->frame_record child ->w2n child+280<=w2n prev ->
w2n rec+104<=w2n child ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).

Lemma nested_frame_geometry root stack fs:nested_frames root stack fs ->
match fs with []=>False |(ev,rec)::tail=>separated_records ev rec tail /\ record_chain_band ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo & Root & Older).
pose proof(parent_cells_above parent prev tail (w2n prev) Geo (N.le_refl _))as Above.
split.
+ split;[exact Frame|split;[exact Gap|]].
refine(footprint_implies _ _ _ _ Above);intros a Bound;split;[right|];lia.
+ destruct Geo as((Lo & End & Al) & ParentGap & _).
change(w2n parent+280<=2965299200) in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,record_band parent prev p ->record_band child rec p).
{ intros p [->|(Upper & Space)];right;lia. }
split;[exact(Extend _ Root)|intros p [->|I];[now left|exact(Extend _ (Older _ I))]].
Qed.




Import Qz3 Qz5 Qz1 Qz5f Qz46 Qz4ad.
Theorem open_nested_child {F}(s t:state 64 F) root stack parent prev tail kind msg sp ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->
nested_frames root stack ((parent,prev)::tail) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M (hp & fp & scratch & (_ & Fp & Sp) & _ & _ & Floor & Order & _) Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as <-.
destruct(nested_frame_geometry _ _ _ Stack)as((Parent & Gap & _) & _).
destruct(frame_open_separation s t parent fp sp ret (proj1 M) Ev Fp S Floor Order ltac:(lia) Parent Run)
as(child & Ret & Kid & Place & _).
destruct(frame_open_record_gap s t parent kind msg ret M Ev (ex_intro _ prev Cur) K Msg Run)
as(actual & rec & A & EvT & RecT & End);rewrite Ret in A;injection A as <-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End Qz13a3.

Module Qz13a4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f5 Qz352 Qz461 Qz466 Qz1097 Qz2f4 Qz45b Qz45f Qz51 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz31f Qz12c7 Qz1a2 Qz90 Qz1 Qz2ff Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz139f Qz940 Qz34d Qz454 Qz1c5.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F) rec:=exists en,
reached root start finish_pop_cont en /\eval en previous_operand=Some(ValWord rec).
Import asm.
Import Qz46a.
Definition pop_assignment (p:prog 64):=match p with
|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>
bool_decide(k=strlit "cur_cont") && bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
|_=>false end.


Definition pop_leaf p:=cont_stable p || pop_assignment p.
End Qz13a4.

Module Qz13a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Call graph (untrusted helper: only used to enumerate the checked set). *)
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[] end
| _=>[] end.
Fixpoint rawstores(p:prog 64):nat:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>rawstores b
| Seq a b|If _ a b=>rawstores a+rawstores b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>rawstores h
| panLang.Store de _=>match ev_offset de with Some _=>0 |None=>1 end
| StoreByte _ _=>1 |_=>0 end.
Definition bodyof f:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Fixpoint reach(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reach n seen rest else if isW1 f then reach n seen rest else reach n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootS r:=filter(fun f=>negb(isW1 f))(reach 5000 [] [r]).
(* Untrusted span-contract inference: per-parameter maximal offset+size requirement from the body and from callee
   contracts, iterated to a fixpoint. The contracts are trusted only through the vm-checked fcheck below. *)
Fixpoint alook(al:list(varname*option(varname*N)))(x:varname):option(varname*N):=match al with []=>None |(y,o)::r=>if bool_decide(y=x) then o else alook r x end.
Definition resolve al e:=match pform e with Some(x,c)=>match alook al x with Some(p,o)=>Some(p,o+c) |None=>None end |None=>None end.
Fixpoint ilook(ix:list(varname*N))(i:varname):option N:=match ix with []=>None |(j,b)::r=>if bool_decide(j=i) then Some b else ilook r i end.
Definition one al e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>[] end.
Definition onei al(ix:list(varname*N)) e n:=match resolve al e with Some(x,o)=>[(x,o+n)]
|None=>match ipat e with Some(x,i,k,_)=>match alook al x,ilook ix i with Some(p,o),Some b=>[(p,o+b*w2n k)] |_,_=>[] end |None=>[] end end.
Section Inf.
Variable sp:funname->list(nat*N).
Definition callreq al ix f args:=if isW1 f then match wreq1 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs |None=>[] end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[] end)(sp f).
Fixpoint ireq al ix(se:senv)(p:prog 64):list(varname*N):=match p with
| Seq a b|If _ a b=>ireq al ix se a++ireq al ix se b
| While g b=>ireq al(ixadd g ix)se b
| Dec y sh e b=>ireq((y,resolve al e)::al)ix((y,sh)::se)b
| DecCall y sh f args b=>callreq al ix f args++ireq((y,None)::al)ix((y,sh)::se)b
| panLang.Call o f args=>callreq al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq((key,None)::al)ix se h |_=>[] end
| panLang.Store de dv=>match ev_offset de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[] end end
| StoreByte de _=>onei al ix de 1
| _=>[] end.
End Inf.
Definition maxreq(rs:list(varname*N))(x:varname):N:=fold_left(fun m r=>if bool_decide(fst r=x) then N.max m(snd r) else m)rs 0.
Fixpoint idx {A}(l:list A)(n:nat):list(nat*A):=match l with []=>[] |a::r=>(n,a)::idx r(S n) end.
Definition spec_of(sp:funname->list(nat*N))(f:funname):list(nat*N):=
let ps:=params f in let rs:=ireq sp(map(fun p=>(fst p,Some(fst p,0)))ps)[] ps(bodyof f) in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint tlook(t:list(funname*list(nat*N)))(f:funname):list(nat*N):=match t with []=>[] |(g,s)::r=>if bool_decide(g=f) then s else tlook r f end.
Fixpoint iter(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t |S n=>iter n fs(map(fun f=>(f,spec_of(tlook t)f))fs) end.
Definition roots:=map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";
"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition allS:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS r))roots [].
Definition T:=iter 30 allS [].
Definition spT:=tlook T.
Definition rootok(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)[] [] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)[]) calleesHere.
Definition closed:=map strlit["pre_identity";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp2_to_g2";"pre_bls_map_fp_to_g1"].
Example closed_ok:forallb rootok closed=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma closed_root:rootok r=true.
Proof. pose proof closed_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma closed_fall f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))[] f=true.
Proof. intro M;pose proof closed_root as A;apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma closed_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))[] [] [] [] (bodyof r)=true.
Proof. pose proof closed_root as A;apply andb_true_iff in A;tauto. Qed.
Lemma okH0:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok0:sok [] start.
Proof. intros x sh G;discriminate G. Qed.
Lemma okG0 q(u:state 64 F):reached(bodyof r)start q u ->okG H [] u.
Proof. intros _ g c p I;destruct I. Qed.




Theorem closed_byte b0 e0 de dv(s:state 64 F) dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(act_byte isW1 wreq1 spT _ [] H(bodyof r)start [] [] C Hd HS HAall closed_chk okG0 okH0 sok0 closed_fall b0 e0 de dv s dst). Qed.
Theorem closed_wcall b0 e0 q(s:state 64 F) f args:act isW1(bodyof r)start b0 e0 q s ->calls_here q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(act_wcall isW1 wreq1 spT _ [] H(bodyof r)start [] [] C Hd HS HAall closed_chk okG0 okH0 sok0 closed_fall b0 e0 q s f args). Qed.
End Closed.
End Qz13a5.

Module Qz13a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* divmnu keeps every cell at or above its q/r/u256_ws spans: the memory-preservation form used by scanned_division_frame. *)
Definition dk_stat:renv:=[(strlit "u256_ws",216)].
Example dk_checked:itrk dv_rl dk_stat [] dv_env dv_ie dv_body=true /\
forallb(fun q=>match q with panLang.Store de _=>match ev_offset de with None=>true |_=>false end |StoreByte _ _=>false |_=>true end)(subs dv_body)=true /\
checked_writes dv_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem divmnu_keeps {F}(en out:state 64 F) rv(q r m n ws addr:word 64):code en=guest_table ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
1<=w2n n ->w2n n<=w2n m ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hq Hr Hm Hn N1 Nm N8 M16 Bq Br Gw Bw E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct dk_checked as(A & Syn & Chk).
destruct dv_checked as(_ & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm') & Kn) & Nn').
assert(O:okH H dv_env en).
{ intros x c p[Eq|[Eq|[]]]L;injection Eq as <- <-;[unfold has_word in Hq;rewrite Hq in L|unfold has_word in Hr;rewrite Hr in L];injection L as <-;unfold H;lia. }
assert(Oi:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m;split;[exact Hm|lia]|exists n;split;[exact Hn|lia]]. }
assert(R:rok dv_rl en).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;unfold has_word in Hm,Hn;rewrite Hm in La;rewrite Hn in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(Kw:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))dv_body=true).
{ unfold root_keeps in Rk;rewrite forallb_forall in Rk;exact(Rk(strlit "u256_ws",640)(or_introl eq_refl)). }
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
assert(HG:forall p(x:state 64 F),lreach dv_body en p x ->okG H dk_stat x).
{ intros p x Rx g c p0[Eq|[]]L;injection Eq as <- <-.
rewrite(proj2(reached_keeps_key _ _ Cl dv_body en p x C Kw(lreach_reached _ _ _ _ Rx)))in L;rewrite Gw in L;injection L as <-;unfold H;lia. }
assert(RK:forall p(x:state 64 F),lreach dv_body en p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(lreach_lkeep _ _ en p x(proj2(andb_true_iff _ _)(conj Km Nm'))Rx)in La.
rewrite(lreach_lkeep _ _ en p x(proj2(andb_true_iff _ _)(conj Kn Nn'))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
assert(So:sok [] en)by(intros x sh G;discriminate G).
destruct dvC_ok as(A1 & A2 & A3).
assert(Split:forall q0(u:state 64 F),reached dv_body en q0 u ->lreach dv_body en q0 u \/exists g,In g dvC /\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(reached_closure dv_body en dvC C
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>memb_in f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:table_writes_separate dv_body en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(ev_offset de)eqn:Ko;[discriminate K|].
pose proof(itrk_store dv_rl dk_stat H dv_body en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK [] dv_env dv_ie de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply misses_below;unfold H in Bd;lia.
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(run_memory_cell dv_body en addr C Lay(dv_body,en)(reached_root _ _)Chk _ out E).
Qed.
End Qz13a6.

Module Qz13a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7 Qz13a6 Qzcbd Qz2fe Qzcbc Qzcb5 Qz2ff.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* scanned_division_frame with its divmnu premise discharged by divmnu_keeps. *)
Example scan_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_suffix=true.
Proof. vm_compute;reflexivity. Qed.


(* digits_divmod level: from a nonzero divisor and m<=8, the scan suffix (clears plus the divmnu call) keeps every cell at or
   above u256_ws+416. The divmnu-entry facts q=ws+216 and u256_ws=ws come from nonzero_workspace_suffix and reached_keeps_key. *)
Example body_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz13a7.

Module Qz13a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7 Qz13a6 Qzcbd Qz2fe Qzcbc Qzcb5 Qz2ff.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13a7 Qz8c Qz2a0 Qzcb0 Qz2fe Qz4e8 Qzcba Qzcbb Qz123 Qz17 Qz49 Qzcbc Qzcbd.
Import extra.
Local Opaque guest_table guestAst evaluate dispatcher.
(* m<=16 variants of divider_call_above / workspace_division_tail / scanned_division_frame (the existing m<=8 theorems are
   unchanged). The n=1 branch is single_digit_workspace_frame (no cap on m); the n>=2 branch is the divmnu premise. *)
Theorem divider_call_above16 {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz7e.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
Theorem workspace_division_tail16 {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above16 b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem scanned_division_frame16 {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite Qz4e8.scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite Qz4e8.scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail16 g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
(* The m<=16 divmnu premise discharged by divmnu_keeps. *)
Theorem scanned_division_keeps16 {F}(s t:state 64 F) q r m n ws addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M L Pn N8 Mm Bq Br Gw Bw E.
refine(scanned_division_frame16 s t q r m n addr ret M L Pn Mm Bq Br _ E).
intros en out rv Re Hq Hr Hm Hn Nm Ev.
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
pose proof(proj2(reached_keeps_key _ _ Cl scan_suffix s _ en(proj1 M)scan_keeps_ws Re))as Gen.
rewrite Gw in Gen.
exact(divmnu_keeps en out rv q r m n ws addr(path_code _ _(proj1 M)_ _ Re)Hq Hr Hm Hn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bq Br Gen Bw Ev).
Qed.
End Qz13a8.

Module Qz13a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7 Qz13a6 Qzcbd Qz2fe Qzcbc Qzcb5 Qz2ff.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13a7 Qz8c Qz2a0 Qzcb0 Qz2fe Qz4e8 Qzcba Qzcbb Qz123 Qz17 Qz49 Qzcbc Qzcbd.
Import extra.
Import Qz13a8 Qzcb6 Qzcb7 Qz4be Qz3e Qz4bf Qz8b8 Qz1d Qz385 Qz8cb Qz2ff Qz3c Qz1b.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Zero guards of u256_divmod (b) and u256_mulmod (m) -> divisor_nonzero at the digits_divmod entry (d). *)
Definition key_limb(key:mlstring) i:exp 64:=RField i(Var Local key).
Definition zero_guard(key:mlstring)(ret:exp 64):prog 64:=
If(Cmp asm.Equal(Op asm.Or[key_limb key 0;key_limb key 1;key_limb key 2;key_limb key 3])(panLang.Const(n2w 0)))
(panLang.Return ret)panLang.Skip.
Lemma zero_guard_passed {F}key ret(s t:state 64 F):evaluate(zero_guard key ret,s)=(None,t) ->divisor_nonzero s key.
Proof.
unfold zero_guard;intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(key_limb key 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(key_limb key 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(key_limb key 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(key_limb key 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|unfold key_limb in A;auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|unfold key_limb in B;auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|unfold key_limb in C;auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|unfold key_limb in D;auto]].
change(evaluate(panLang.Return ret,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s ret);[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
(* framed extended with branches that cannot fall through (tail calls / returns): the u256_mulmod routes step over
   [if p.1==0 {return u256_mod(..)}] and over the small-product branch, both of which end in TailCall. *)
Fixpoint never_normal(p:prog 64):bool:=match p with
|Call None _ _|panLang.Return _=>true |Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>never_normal b |_=>false end.
Lemma never_normal_sound {F} p:never_normal p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Ck st fin E.
- destruct(normal_decl _ _ _ _ _ _ E) as(val & u & _ & Body & _);exact(IHp Ck _ _ Body).
- destruct(seq_done _ _ _ _ E) as(u & _ & Body);exact(IHp2 Ck _ _ Body).
- destruct o;[discriminate Ck|exact(tail_never_normal _ _ _ _ E)].
- destruct(normal_binding_route _ _ _ _ _ _ _ E) as(en & last & _ & Body & _);exact(IHp Ck _ _ Body).
- exact(ends_with_return_sound(panLang.Return e) eq_refl st fin E).
Qed.
Fixpoint framed_t key(p:prog 64):bool:=never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end.
Lemma framed_t_unfold key p:framed_t key p=(never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end).
Proof. destruct p;reflexivity. Qed.
Lemma framed_t_sound {F} key p:framed_t key p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intros Ck st fin E;rewrite framed_t_unfold in Ck;
(destruct(never_normal _) eqn:Nn;[destruct(never_normal_sound _ Nn _ _ E)|]);
(destruct(framed key _) eqn:Fr;[exact(framed_sound key _ Fr st fin None E Logic.I)|]);
cbn [orb] in Ck;try discriminate Ck;apply andb_true_iff in Ck as(A & B).
- destruct(seq_done _ _ _ _ E) as(u & Ea & Eb);rewrite(IHp2 B _ _ Eb);exact(IHp1 A _ _ Ea).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st e) as[[[w]| |]|];try discriminate E;
lazymatch type of E with context[if ?c then _ else _]=>destruct c end;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
Qed.
Fixpoint slot_t(key:mlstring) ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed_t key a &&slot_t key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_t key rest b
|conditional_yes::rest,If _ a _=>slot_t key rest a
|conditional_no::rest,If _ _ b=>slot_t key rest b
|seq_first::rest,Seq a b=>framed_t key b &&slot_t key rest a
|_,_=>false end.
Theorem slot_t_sound {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_t key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first [apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];exact(framed_t_sound _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;[reflexivity|];exact(framed_t_sound _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
Definition mulmod_body:=function_body guestFn_u256_mulmod.
Example mulmod_guard_shape:exists x sh e rest,mulmod_body=Seq(zero_guard(strlit "m")(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))(Dec x sh e rest).
Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Definition digits_site(k:word 64):prog 64:=TailCall(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local(strlit "m")].
Definition digits_marker k(p:prog 64):=match p with Call None f [Var Local u;panLang.Const w;Var Local b]=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(u=strlit "u") &&bool_decide(b=strlit "m") &&bool_decide(w=k)|_=>false end.
Definition small_route:=[seq_second;declaration_tail;seq_first;conditional_yes;binding_tail;seq_second;seq_second].
Definition full_route:=[seq_second;declaration_tail;seq_second;binding_tail;seq_second;seq_second].
Example small_site_route:unique_route small_route(digits_marker(n2w 4))mulmod_body(digits_site(n2w 4)) /\
slot_t(strlit "m")small_route mulmod_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example full_site_route:unique_route full_route(digits_marker(n2w 16))mulmod_body(digits_site(n2w 16)) /\
slot_t(strlit "m")full_route mulmod_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






(* Call site -> digits_divmod entry: the callee body is scan_body, m is the literal, d inherits the nonzero limb. *)
Lemma digits_entry {F}(call:state 64 F) key k pc ls sh:code call=guest_table ->divisor_nonzero call key ->
Qz7e.entry_call call(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local key]pc ls sh ->
pc=scan_body /\has_word(set_locals ls(dec_clock call))(strlit "m")k /\divisor_nonzero(set_locals ls(dec_clock call))(strlit "d").
Proof.
intros Cc(j & limb & J & Read & Nz)(vs & Args & Lookup & Cl).
cbn [OPT_MMAP eval] in Args;destruct(FLOOKUP(locals call)(strlit "u")) as[inp|] eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)key) as[b|] eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(scan_body,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
rewrite Cc in Lookup;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ Lookup) as(-> & ->).
split;[reflexivity|split].
- unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- exists j,limb;split;[exact J|split;[|exact Nz]];cbn [eval] in Read;rewrite B in Read.
cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
(* From a nonzero call-site argument to the digits_divmod suffix frame, m<=16 (DivisionFrame16). *)


(* The three digits_divmod sites on the signature path. *)
End Qz13a9.

Module Qz13aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7 Qz13a6 Qzcbd Qz2fe Qzcbc Qzcb5 Qz2ff.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13a7 Qz8c Qz2a0 Qzcb0 Qz2fe Qz4e8 Qzcba Qzcbb Qz123 Qz17 Qz49 Qzcbc Qzcbd.
Import extra.
Import Qz13a8 Qzcbe Qzdd5 Qzcb5 Qzcb1 Qz7 Qz1a3 Qz191 Qzcb6 Qzcb7 Qz1d Qz13a9.
Local Opaque guest_table guestAst evaluate dispatcher.
(* One memory frame for the whole digits_divmod body (prefix: three workspace declarations, the u256_to_digits packing
   of d into v=u256_ws+560, the two read-only digits_len bindings; suffix: clears plus divmnu). Every cell at or above
   u256_ws+624 is kept, for m<=16. *)
Lemma decl_mem {F} k sh e p root(start s t:state 64 F) ret:
reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact Read|split;[exact At|split;[exact Tail|rewrite Final;reflexivity]]].
Qed.
Theorem digits_divmod_frame {F}(s t:state 64 F) ws m up addr ret:mapped s ->has_word s(strlit "u")up ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "m")m ->w2n m<=16 ->divisor_nonzero s(strlit "d") ->
w2n ws+640<=dimword 64 ->w2n ws+624<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Hu Ws Hm Mb Nz Room Above E.
destruct(decl_mem _ _ _ _ _ _ _ _ _ (reached_root scan_body s) E) as(q & z1 & Q & R1 & T1 & F1).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 Ws) in Q;injection Q as <-.
destruct(decl_mem _ _ _ _ _ _ _ _ _ R1 T1) as(r & z2 & Rr & R2 & T2 & F2).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 Ws) in Rr end;injection Rr as <-.
destruct(decl_mem _ _ _ _ _ _ _ _ _ R2 T2) as(v & z3 & Pv & R3 & T3 & F3).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 Ws) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(head:=st) in * end.
assert(Lh:has_word head(strlit "v")(ws+n2w 560)%w /\has_word head(strlit "m")m /\has_word head(strlit "q")(ws+n2w 216)%w /\
has_word head(strlit "r")(ws+n2w 352)%w /\FLOOKUP(locals head)(strlit "d")=FLOOKUP(locals s)(strlit "d")).
{ unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Lh as(Vh & Mh & Qh & Rh & Dh).
assert(Nh:divisor_nonzero head(strlit "d")) by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite Dh;exact Read|exact Nz]]).
assert(Memh:memory head=memory s) by reflexivity.
assert(Ch:code head=guest_table) by exact(proj1 M).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560) by(apply frame_slot_offset;lia).
destruct(returning_sequence pack_digits _ head z3 ret eq_refl T3) as(a & Pack & Pair).
destruct(packed_denominator_frame head a _ addr Ch Vh Nh ltac:(rewrite W560;lia) Pack) as(Ka & i & dg & I & Dom & Cell & Dnz).
pose proof(discard_call_locals _ _ _ _ Pack) as La.
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pack) Ch).
assert(Ra:reached scan_body s scan_pair a) by(eapply reached_trans;[exact R3|eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]]).
assert(Va:has_word a(strlit "v")(ws+n2w 560)%w) by(unfold has_word;rewrite La;exact Vh).
destruct(scanned_length_binding a z3 "n" "v" (panLang.Const(n2w 8)) _ _ (n2w 8) ret Ca Va eq_refl Pair) as(n & mid & last & Nb & MG & Clause & Rb & Eb & Mt).
pose proof(Clause i dg eq_refl I Dom Cell Dnz) as Npos.
lazymatch type of Eb with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by(rewrite<-(path_code _ _ Ca _ _ Rb);reflexivity).
assert(Mmb:eval b(local_arg "m")=Some(ValWord m)) by(unfold b;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE,La,Mh;reflexivity).
assert(Ub:has_word b(strlit "u")up) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La;
unfold head;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hu).
destruct(scanned_length_binding b last "mm" "u" (local_arg "m") scan_suffix up m ret Cb Ub Mmb Eb) as(mm & mid2 & last2 & Mb2 & MG2 & _ & Ru & Eu & Mt2).
lazymatch type of Eu with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Ru':reached scan_body s scan_suffix u) by(eapply reached_trans;[eapply reached_trans;[exact Ra|exact Rb]|exact Ru]).
assert(Lu:division_tail_layout u(ws+n2w 216)%w(ws+n2w 352)%w mm n).
{ unfold division_tail_layout;repeat split;unfold has_word,u,b;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE,?La;
try reflexivity;first[exact Qh|exact Rh]. }
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ M Ru').
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
pose proof(proj2(reached_keeps_key _ _ Cl scan_body s scan_suffix u(proj1 M)body_keeps_ws Ru'))as Gu;rewrite Ws in Gu.
assert(Wq:w2n(ws+n2w 216)%w=w2n ws+216)by(apply frame_slot_offset;lia).
assert(Wr:w2n(ws+n2w 352)%w=w2n ws+352)by(apply frame_slot_offset;lia).
change(w2n(n2w 8:word 64))with 8 in Nb.
pose proof(scanned_division_keeps16 u last2 _ _ mm n ws addr ret Mu Lu ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(rewrite Wq;lia) ltac:(rewrite Wr;lia) Gu ltac:(lia) Eu) as K.
rewrite F1,F2,F3,Mt,Mt2,K.
change(memory u)with(memory mid2);rewrite(f_equal fst MG2:memory mid2=memory b).
change(memory b)with(memory mid);rewrite(f_equal fst MG:memory mid=memory a);exact Ka.
Qed.
(* Call-site form: a digits_divmod(u,k,key) call with nonzero key and k<=16 keeps every cell at or above u256_ws+624. *)
End Qz13aa.

Module Qz13ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz2f5 Qz1243 Qz1244 Qz13a5.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Second batch: roots that need the static table (StaticKeep.statT) and the divmnu summary.
   divmnu is a summarized call (isW1) with destination requirements q+128 and r+64 (wreq1); its own footprint
   (writes within [q,q+128), [r,r+64) and u256_ws[0,216)) is the explicit residual obligation. *)
Definition rootok2(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)statT [] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)statT) calleesHere && root_keeps(bodyof r).
Definition closed2:=map strlit["pre_ecrecover";"pre_p256verify"].
Example closed2_ok:forallb rootok2 closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed2.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup obligation: every static holds an address with its room below H. *)
Hypothesis Start:okG H statT start.
Lemma c2_root:rootok2 r=true.
Proof. pose proof closed2_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma c2_fall f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))statT f=true.
Proof. intro M;pose proof c2_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma c2_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))statT [] [] [] (bodyof r)=true.
Proof. pose proof c2_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A;tauto. Qed.
Lemma c2_keeps:root_keeps(bodyof r)=true.
Proof. pose proof c2_root as A;apply andb_true_iff in A;tauto. Qed.
Lemma c2_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C c2_keeps Start q u). Qed.
Lemma okH2:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok2:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed2_byte b0 e0 de dv(s:state 64 F) dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(act_byte isW1 wreq1 spT _ statT H(bodyof r)start [] [] C Hd HS HAall c2_chk c2_HG okH2 sok2 c2_fall b0 e0 de dv s dst). Qed.
Theorem closed2_wcall b0 e0 q(s:state 64 F) f args:act isW1(bodyof r)start b0 e0 q s ->calls_here q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(act_wcall isW1 wreq1 spT _ statT H(bodyof r)start [] [] C Hd HS HAall c2_chk c2_HG okH2 sok2 c2_fall b0 e0 q s f args). Qed.


End Closed2.
End Qz13ab.

Module Qz13ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz2f5 Qz1243 Qz1244 Qz13a5.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13a9 Qz13aa Qzcb6 Qzcb7 Qz4be Qz4bf Qz320 Qz46b Qz2f4 Qz46c Qz34f Qz1d Qz13ab Qzcb5 Qz2fe Qz4e8 Qz13a8 Qzcb1 Qzcbe Qzcb2 Qz2fd Qz7 Qz17 Qzcb4 Qz3e Qzcb0 Qz2ff Qz1245 Qz1246 Qz1247.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Signature roots, divmnu residual. Part A: route recovery under an arbitrary root (the lead's recover_route is stated
   for SourceEntry.entry_call; root_ok adds the per-root site checks). *)
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=
match collect_sites(immediate_mark mark)root with []=>true|_=>false end &&
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root &&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F) q:
sole_parent mark parent ->root_ok root mark=true ->code start=guest_table ->reached root start q s ->mark q=true ->
exists x,reached root start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & _ & _) Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Ro & Off);apply andb_true_iff in Ro as(Cs & Initial);apply negb_true_iff in Off.
destruct(reached_incoming mark _ _ D P root start s q C Initial Off At M) as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I.
assert(G:guest_sites(immediate_mark mark)root=[parent]).
{ unfold guest_sites in *;destruct(collect_sites _ root);[exact Only|discriminate Cs]. }
rewrite G in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(path_mark rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=guest_table ->reached root start goal last ->
exists entry,reached root start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route route_root_ok] in H,Ro;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail);apply andb_true_iff in Ro as(Ro1 & Ro2).
destruct(IH b Tail Ro2 C R) as(u & At & Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Parents Ro1 C At(unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Lemma entry_sok {F}(s:state 64 F) f args bd ls rt:code s=guest_table ->Qz7e.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & L & _);unfold lookup_code in L;rewrite C in L;unfold params.
destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(rel_len _ _ Rel);lia.
Qed.
(* Part B: the zero guards at the four digits_divmod sites, under the root of a signature precompile. *)
Definition is_if(p:prog 64):bool:=match p with If _ _ _=>true|_=>false end.
Lemma seq_second_child {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->is_if a=true ->is_if b=false ->evaluate(a,s)=(None,u).
Proof. intros E Ia Nb;inversion E;subst;[congruence|assumption]. Qed.
Lemma guarded_site {F} root body key ret rest ds mark goal(start s:state 64 F):code start=guest_table ->
body=Seq(zero_guard key ret)rest ->is_if rest=false ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->
slot_t key ds body=true ->hd_error ds=Some seq_second ->reached root start goal s ->divisor_nonzero s key.
Proof.
intros C Shape NI U Ro Slot Hd At.
destruct(recover_route_at _ _ _ _ _ _ _ U Ro C At) as(v & V & Path).
pose proof(slot_t_sound _ _ _ _ _ _ _ U Slot(path_code _ _ C _ _ V)Path) as Same.
destruct ds as[|d ds];[discriminate Hd|injection Hd as ->].
destruct Path as(q & u & Desc & Edge & _).
rewrite Shape in Edge,Desc;injection Desc as <-.
pose proof(seq_second_child _ _ _ _ Edge eq_refl NI) as Selected.
destruct(zero_guard_passed _ _ _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition addmod_body:=function_body guestFn_u256_addmod.
Definition addmod_route:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example addmod_site_route:unique_route addmod_route(digits_marker(n2w 10))addmod_body(digits_site(n2w 10)) /\
slot_t(strlit "m")addmod_route addmod_body=true /\slot_t(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wrapper_shape:exists x sh f a t,divisor_wrapper=Seq(zero_guard(strlit "b")(panLang.RStruct(repeat(panLang.Const(n2w 0))8)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example addmod_shape:exists x sh f a t,addmod_body=Seq(zero_guard(strlit "m")(panLang.RStruct(repeat(panLang.Const(n2w 0))4)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example sites_root_ok:forallb(fun r=>route_root_ok(bodyof r)wrapper_route packed_call_marker divisor_wrapper &&
route_root_ok(bodyof r)addmod_route(digits_marker(n2w 10))addmod_body &&
route_root_ok(bodyof r)small_route(digits_marker(n2w 4))mulmod_body &&route_root_ok(bodyof r)full_route(digits_marker(n2w 16))mulmod_body)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Lemma site_roots:route_root_ok(bodyof r)wrapper_route packed_call_marker divisor_wrapper=true /\
route_root_ok(bodyof r)addmod_route(digits_marker(n2w 10))addmod_body=true /\
route_root_ok(bodyof r)small_route(digits_marker(n2w 4))mulmod_body=true /\route_root_ok(bodyof r)full_route(digits_marker(n2w 16))mulmod_body=true.
Proof. pose proof sites_root_ok as A;rewrite forallb_forall in A;pose proof(A r Ir) as B;repeat rewrite andb_true_iff in B;tauto. Qed.
Lemma divmod_guarded s:reached(bodyof r)start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
destruct wrapper_shape as(x & sh & f & a & t & Sh).
exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 reached_pack_route)(proj1 site_roots)(proj2(proj2 addmod_site_route))eq_refl).
Qed.
Lemma addmod_guarded s:reached(bodyof r)start(digits_site(n2w 10))s ->divisor_nonzero s(strlit "m").
Proof.
destruct addmod_shape as(x & sh & f & a & t & Sh).
exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 addmod_site_route)(proj1(proj2 site_roots))(proj1(proj2 addmod_site_route))eq_refl).
Qed.
Lemma mulmod_guarded k s:(k=n2w 4 \/k=n2w 16) ->reached(bodyof r)start(digits_site k)s ->divisor_nonzero s(strlit "m").
Proof.
destruct mulmod_guard_shape as(x & sh & e & t & Sh).
intros[->| ->].
- exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 small_site_route)(proj1(proj2(proj2 site_roots)))(proj2 small_site_route)eq_refl).
- exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 full_site_route)(proj2(proj2(proj2 site_roots)))(proj2 full_site_route)eq_refl).
Qed.
End Sites.
(* Part C: every digits_divmod activation under a signature root comes from one of the four guarded sites. *)
Definition dd_call(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Definition dd_allowed(f:funname):bool:=bool_decide(f=strlit "digits_divmod").
Definition sb_mark(p:prog 64):bool:=match p with Dec k _ (Op asm.Add[Var Global g;panLang.Const c]) _=>
bool_decide(k=strlit "q") &&bool_decide(g=strlit "u256_ws") &&bool_decide(c=n2w 216)|_=>false end.
Example sb_origin:forallb(declaration_origin sb_mark dd_allowed)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent sb_mark no_origin)(fun _=>true))(functions guestAst)=true /\sb_mark Qz2fe.scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_roots:forallb(fun r=>excludes_site(disallowed_parent sb_mark no_origin)(fun _=>true)(bodyof r) &&negb(sb_mark(bodyof r)) &&
match collect_sites dd_call(bodyof r) with []=>true|_=>false end)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Example dd_sites_eq:List.flat_map(collect_decl dd_call)(functions guestAst)=[packed_call_site;digits_site(n2w 10);digits_site(n2w 4);digits_site(n2w 16)].
Proof. vm_compute;reflexivity. Qed.
Example pcs_shape:exists t,packed_call_site=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "digits_divmod")
[Var Local(strlit "u");panLang.Const(n2w 8);Var Local(strlit "b")]t.
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem dd_entry {F} r(start en:state 64 F):In r closed2 ->code start=guest_table ->reached(bodyof r)start Qz2fe.scan_body en ->
exists k,(k=n2w 8 \/k=n2w 10 \/k=n2w 4 \/k=n2w 16) /\has_word en(strlit "m")k /\divisor_nonzero en(strlit "d").
Proof.
intros Ir C R.
destruct sb_origin as(D & P & Mk).
pose proof sb_roots as A;rewrite forallb_forall in A;pose proof(A r Ir) as B;repeat rewrite andb_true_iff in B;destruct B as((Initial & Off) & Cs);apply negb_true_iff in Off.
destruct(reached_incoming sb_mark no_origin dd_allowed D P(bodyof r)start en _ C Initial Off R Mk)
as(p & u & Rp & Edge & [Bad|(f & args & ls & rt & Al & Here & En & ->)]);[discriminate Bad|].
apply bool_decide_spec in Al;subst f.
assert(Sel:dd_call p=true) by(destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [dd_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dd_call _ _ _ _ C Rp Sel) as I.
assert(G:guest_sites dd_call(bodyof r)=[packed_call_site;digits_site(n2w 10);digits_site(n2w 4);digits_site(n2w 16)]).
{ unfold guest_sites;destruct(collect_sites dd_call(bodyof r));[exact dd_sites_eq|discriminate Cs]. }
pose proof(path_code _ _ C _ _ Rp) as Cu.
rewrite G in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(divmod_guarded r start Ir C u Rp) as Nz.
destruct pcs_shape as(t & Sh);rewrite Sh in Here;destruct Here as(_ & <-).
destruct(digits_entry u(strlit "b")(n2w 8)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 8);auto.
- pose proof(addmod_guarded r start Ir C u Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 10)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 10);auto.
- pose proof(mulmod_guarded r start Ir C(n2w 4)u(or_introl eq_refl)Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 4)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 4);auto 6.
- pose proof(mulmod_guarded r start Ir C(n2w 16)u(or_intror eq_refl)Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 16)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 16);auto 6.
Qed.
(* Part D: from a digits_divmod entry (m=k<=16, d nonzero) to its divmnu call: 1<=n<=8 and n<=mm<=k. *)
Definition div_route:=[declaration_tail;declaration_tail;declaration_tail;seq_second;binding_tail;binding_tail;declaration_tail;
seq_second;seq_second;seq_second;seq_second;seq_first].
Definition dv_call(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "divmnu")|_=>false end.
Example div_route_ok:unique_route div_route dv_call Qz2fe.scan_body divide_call /\
forallb(fun r=>route_root_ok(bodyof r)div_route dv_call Qz2fe.scan_body)closed2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_shape:Qz2fe.scan_body=Dec(strlit "q")One(workspace_address 216)(Dec(strlit "r")One(workspace_address 352)
(Dec(strlit "v")One(workspace_address 560)(Seq pack_digits scan_pair))).
Proof. vm_compute;reflexivity. Qed.


Definition ptag(p:prog 64):nat:=match p with Seq _ _=>1|If _ _ _=>2|While _ _=>3|Call _ _ _=>4|DecCall _ _ _ _ _=>5|Dec _ _ _ _=>6|_=>0 end.
Lemma seq2_child {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->ptag a<>ptag b ->evaluate(a,s)=(None,u).
Proof. intros E N;inversion E;subst;[exfalso;apply N;reflexivity|assumption]. Qed.
Definition pargs(p:prog 64):nat:=match p with Call _ _ a=>length a|_=>0 end.
Lemma seq1_child {F} a b(s u:state 64 F):child_run(Seq a b)s a u ->pargs a<>pargs b ->u=s.
Proof. intros E N;inversion E;subst;[reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma dec_child {F} x sh e p(s u:state 64 F):child_run(Dec x sh e p)s p u ->exists v,eval s e=Some v /\u=set_var x v s.
Proof. intro E;inversion E;subst;eauto. Qed.
Lemma hw_other {F}(s:state 64 F) k x v w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;intros H N;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k)) as[E|_];[contradiction|exact H]. Qed.
Lemma hw_same {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x)) as[_|E];[reflexivity|contradiction E;reflexivity]. Qed.
Lemma mapped_set {F}(s:state 64 F) x v:mapped s ->mapped(set_var x v s).
Proof. intros(Cm & Dm);split;[exact Cm|exact Dm]. Qed.
Lemma ws_eval_inv {F}(s:state 64 F) off v:eval s(workspace_address off)=Some v ->
exists ws,FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) /\v=ValWord(ws+n2w off)%w.
Proof.
intro E;destruct(FLOOKUP(globals s)(strlit "u256_ws")) as[g|] eqn:G.
- destruct g as[[w]|vs|nm fs].
+ exists w;split;[reflexivity|];rewrite(workspace_address_eval s w off G) in E;injection E as <-;reflexivity.
+ cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
+ cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
- cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
Qed.
Theorem divmnu_site_lengths {F} root(start en s:state 64 F) k:code start=guest_table ->mapped en ->
reached root start Qz2fe.scan_body en ->(forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64) ->
has_word en(strlit "m")k ->w2n k<=16 ->divisor_nonzero en(strlit "d") ->follows_route div_route Qz2fe.scan_body en divide_call s ->
exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros C M R Room Hm K16 Nz Fol.
pose proof(proj1 div_route_ok) as U.
rewrite sb_shape in Fol,U.
unfold scan_pair,length_bind in Fol,U.
rewrite Qz4e8.scan_blocks in Fol.
rewrite Qz4e8.scan_blocks in U.
cbn [follows_route descend div_route] in Fol.
destruct Fol as(b1 & u1 & D1 & E1 & b2 & u2 & D2 & E2 & b3 & u3 & D3 & E3 & b4 & u4 & D4 & E4 & b5 & u5 & D5 & E5 &
b6 & u6 & D6 & E6 & b7 & u7 & D7 & E7 & b8 & u8 & D8 & E8 & b9 & u9 & D9 & E9 & b10 & u10 & D10 & E10 & b11 & u11 & D11 & E11 &
b12 & u12 & D12 & E12 & -> & ->).
injection D1 as <-;injection D2 as <-;injection D3 as <-;injection D4 as <-;injection D5 as <-;injection D6 as <-;
injection D7 as <-;injection D8 as <-;injection D9 as <-;injection D10 as <-;injection D11 as <-;clear D12.
(* declarations q, r, v *)
destruct(dec_child _ _ _ _ _ _ E1) as(v1 & V1 & ->);destruct(ws_eval_inv _ _ _ V1) as(ws & Ws & ->).
destruct(dec_child _ _ _ _ _ _ E2) as(v2 & V2 & ->).
destruct(dec_child _ _ _ _ _ _ E3) as(v3 & V3 & ->).
pose proof(Room ws Ws) as Rws.
lazymatch type of V3 with eval ?st _=_=>rewrite(workspace_address_eval st ws 560 Ws) in V3 end;injection V3 as <-.
lazymatch type of E4 with child_run _ ?st _ _=>set(h:=st) in * end.
assert(Mh:mapped h) by(unfold h;repeat apply mapped_set;exact M).
assert(Vh:has_word h(strlit "v")(ws+n2w 560)%w) by exact(hw_same _ _ _).
assert(Dh:FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals en)(strlit "d")).
{ unfold h;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _) as[E|_];[discriminate E|]);reflexivity. }
assert(Mmh:has_word h(strlit "m")k) by(unfold h;repeat apply hw_other;first[exact Hm|discriminate]).
assert(Nh:divisor_nonzero h(strlit "d")) by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite Dh;exact Read|exact Nz]]).
(* packing *)
pose proof(seq2_child _ _ _ _ E4 ltac:(discriminate)) as Pack.
assert(W624:w2n(ws+n2w 624)%w=w2n ws+624) by(apply frame_slot_offset;lia).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560) by(apply frame_slot_offset;lia).
destruct(packed_denominator_frame h u4 _ (ws+n2w 624)%w(proj1 Mh)Vh Nh ltac:(rewrite W560,W624;lia) Pack) as(_ & i & dg & I & Dom & Cell & Dnz).
pose proof(discard_call_locals _ _ _ _ Pack) as L4.
assert(M4:mapped u4) by exact(mapped_preserved _ _ _ _ Pack Mh).
(* digits_len(v,8) *)
destruct U as(_ & _ & _ & _ & U5).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U5(proj1 M4)E5) as(bd5 & ls5 & rt5 & val5 & z5 & En5 & Run5 & ->).
destruct En5 as(vs5 & Args5 & L5 & _).
unfold Qz2fe.local_arg in Args5;cbn [extra.OPT_MMAP eval] in Args5;rewrite L4 in Args5;unfold has_word in Vh;rewrite Vh in Args5;injection Args5 as <-.
assert(Dl:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite(proj1 M4) in L5;destruct(point_dispatch _ _ _ _ Dl _ _ _ _ L5) as(-> & ->).
lazymatch type of Run5 with evaluate(_,?st)=_=>set(c5:=st) in * end.
assert(P5:has_word c5(strlit "p")(ws+n2w 560)%w /\has_word c5(strlit "n")(n2w 8)) by
(split;unfold c5,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct P5 as(P5 & N5).
destruct(nonzero_packed_length c5 z5 _ i dg val5(proj1 M4)I P5 N5 Dom Cell Dnz Run5) as(n & -> & Npos & N8).
assert(Mz5:mapped z5) by exact(mapped_preserved _ _ _ _ Run5(conj(proj1 M4)(proj2 M4))).
(* digits_len(u,m) *)
destruct U5 as(_ & U6).
lazymatch type of E6 with child_run _ ?st _ _=>set(h6:=st) in * end.
assert(M6:mapped h6) by(unfold h6;apply mapped_set;destruct Mz5 as(Cz & Dz);split;[exact Cz|exact Dz]).
assert(Hm6:has_word h6(strlit "m")k) by(unfold h6;apply hw_other;[unfold has_word;cbn [set_locals locals];rewrite L4;exact Mmh|discriminate]).
assert(Hn6:has_word h6(strlit "n")n) by exact(hw_same _ _ _).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U6(proj1 M6)E6) as(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & ->).
destruct En6 as(vs6 & Args6 & L6 & _).
unfold Qz2fe.local_arg in Args6;cbn [extra.OPT_MMAP eval] in Args6;unfold has_word in Hm6;rewrite Hm6 in Args6.
destruct(FLOOKUP(locals h6)(strlit "u")) as[uv|];[injection Args6 as <-|discriminate Args6].
rewrite(proj1 M6) in L6;destruct(point_dispatch _ _ _ _ Dl _ _ _ _ L6) as(-> & ->).
lazymatch type of Run6 with evaluate(_,?st)=_=>set(c6:=st) in * end.
assert(N6:has_word c6(strlit "n")k) by(unfold c6,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(digits_length_result c6 z6 k val6 N6 Run6) as(mm & -> & Mmk).
assert(Mz6:mapped z6) by exact(mapped_preserved _ _ _ _ Run6(conj(proj1 M6)(proj2 M6))).
(* i, clear_q, shorter, reset_i, clear_r *)
destruct(dec_child _ _ _ _ _ _ E7) as(v7 & _ & ->).
assert(Fq1:framed(strlit "mm")clear_q=true) by(vm_compute;reflexivity).
assert(Fq2:framed(strlit "n")clear_q=true) by(vm_compute;reflexivity).
assert(Fi1:framed(strlit "mm")reset_i=true) by(vm_compute;reflexivity).
assert(Fi2:framed(strlit "n")reset_i=true) by(vm_compute;reflexivity).
assert(Fr1:framed(strlit "mm")clear_r=true) by(vm_compute;reflexivity).
assert(Fr2:framed(strlit "n")clear_r=true) by(vm_compute;reflexivity).
lazymatch type of E8 with child_run _ ?st _ _=>set(h8:=st) in * end.
assert(CL8:compare_lengths h8 mm n).
{ split;[unfold h8;apply mapped_set;apply mapped_set;destruct Mz6 as(Cz & Dz);split;[exact Cz|exact Dz]|split].
- unfold h8;apply hw_other;[exact(hw_same _ _ _)|discriminate].
- unfold h8;apply hw_other;[|discriminate];apply hw_other;[|discriminate];unfold has_word;cbn [set_locals locals];exact Hn6. }
pose proof(seq2_child _ _ _ _ E8 ltac:(discriminate)) as Q8.
pose proof(same_lengths _ _ _ _ _ Fq1 Fq2 CL8 Q8) as CL9.
pose proof(seq2_child _ _ _ _ E9 ltac:(discriminate)) as Q9.
destruct(shorter_falls _ _ _ _ CL9 Q9) as(-> & Le).
pose proof(seq2_child _ _ _ _ E10 ltac:(discriminate)) as Q10.
pose proof(same_lengths _ _ _ _ _ Fi1 Fi2 CL9 Q10) as CL10.
pose proof(seq2_child _ _ _ _ E11 ltac:(discriminate)) as Q11.
pose proof(same_lengths _ _ _ _ _ Fr1 Fr2 CL10 Q11) as CL11.
pose proof(seq1_child _ _ _ _ E12 ltac:(vm_compute;discriminate)) as ->.
destruct CL11 as(_ & Hmm & Hnn).
exists mm,n;repeat split;try assumption;lia.
Qed.
(* Part E: the divmnu residual of PrecompileBatch2 closed for pre_ecrecover and pre_p256verify. *)
Example dv_sites_eq:List.flat_map(collect_decl dv_call)(functions guestAst)=[divide_call] /\
forallb(fun r=>match collect_sites dv_call(bodyof r) with []=>true|_=>false end)closed2=true.
Proof. vm_compute;split;reflexivity. Qed.
Example divmnu_req:wreq1(strlit "divmnu")division_args=Some[(local_arg "q",128);(local_arg "r",64)].
Proof. vm_compute;reflexivity. Qed.
Section Closed2Divmnu.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
Lemma divmnu_call_site b0 e0 p(s:state 64 F) args:act isW1(bodyof r)start b0 e0 p s ->calls_here p(strlit "divmnu")args ->
p=divide_call /\args=division_args /\exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros A Here.
pose proof(act_reached isW1 _ _ _ _ _ _ A) as Rp.
assert(Sel:dv_call p=true) by(destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [dv_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dv_call _ _ _ _ C Rp Sel) as I.
destruct dv_sites_eq as(Sites & Roots);rewrite forallb_forall in Roots;pose proof(Roots r Ir) as Cs.
assert(G:guest_sites dv_call(bodyof r)=[divide_call]) by(unfold guest_sites;destruct(collect_sites dv_call(bodyof r));[exact Sites|discriminate Cs]).
rewrite G in I;destruct I as[<-|[]].
split;[reflexivity|split;[destruct Here as(_ & <-);reflexivity|]].
destruct div_route_ok as(U & RO);rewrite forallb_forall in RO.
destruct(recover_route_at _ _ _ _ _ _ _ U(RO r Ir)C Rp) as(en & Ren & Fol).
destruct(dd_entry r start en Ir C Ren) as(k & Ks & Hm & Nz).
assert(Men:mapped en) by exact(path_mapped _ _ _ _ Mst Ren).
assert(Room:forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64).
{ intros ws W;pose proof(okG_reached H(bodyof r)start C(c2_keeps r Ir)Start _ _ Ren(strlit "u256_ws")640 ws(or_introl eq_refl)W);lia. }
assert(K16:w2n k<=16) by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
exact(divmnu_site_lengths _ start en s k C Men Ren Room Hm K16 Nz Fol).
Qed.
Theorem closed2_divmnu_stores b0 e0 p(s:state 64 F) args bd ls rt de dv(u:state 64 F) dst v:
act isW1(bodyof r)start b0 e0 p s ->calls_here p(strlit "divmnu")args ->Qz7e.entry_call s(strlit "divmnu")args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(panLang.Store de dv)u ->ev_offset de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A Here En Rs K D V.
destruct(divmnu_call_site _ _ _ _ _ A Here) as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
pose proof(act_reached isW1 _ _ _ _ _ _ A) as Rp.
pose proof(path_code _ _ C _ _ Rp) as Cs.
destruct(closed2_wcall r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl) as(rs & Req & Rooms).
rewrite divmnu_req in Req;injection Req as <-.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn [List.map Qz2fe.local_arg extra.OPT_MMAP eval] in Args.
unfold has_word in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q")) as[vq|] eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r")) as[vr|] eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u")) as[vu|] eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v")) as[vv|] eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
rewrite Cs in L;destruct(point_dispatch _ _ _ _ Dd _ _ _ _ L) as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st) in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst div_params,[vq;vr;vu;ValWord mm;vv;ValWord n]))x) by reflexivity.
assert(O:okH H dv_env e).
{ intros x c p0[Eq|[Eq|[]]] Lx;injection Eq as <- <-;rewrite Le in Lx;cbn [div_params List.map list.MAP list.ZIP] in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(G:okG H statT e) by exact(okG_reached H(bodyof r)start C(c2_keeps r Ir)Start _ _ Rp).
exact(divmnu_call_stores e u H de dv dst v Cs Hd O Oi Rl So G Rs K D V).
Qed.
(* Root form: every raw store reached in a pre_ecrecover / pre_p256verify run, inside a checked activation or inside a
   divmnu call, ends at or below H (stores inside the other summarized W calls are their own footprints). *)


End Closed2Divmnu.
End Qz13ac.

Module Qz13ad.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f5 Qz352 Qz461 Qz466 Qz1097 Qz2f4 Qz45b Qz45f Qz51 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz31f Qz12c7 Qz1a2 Qz90 Qz1 Qz2ff Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz139f Qz940 Qz34d Qz454 Qz1c5.
Import Qz13a4 Qzf4a Qzf49 Qz44f Qz4be Qz13ac Qz151 Qz5f2 Qzdb Qz3c Qz1c8 Qz324 Qz1bf Qz1c2 Qz7f.













Import Qz455 Qz453 Qz452 Qz431 Qz1c1 Qz251 Qz1c6 Qzd8a.
Lemma finish_entry_current_key {F}(s fin:state 64 F) key:
(key=strlit "ev" \/key=strlit "cur_cont") ->
code s=guest_table ->reached frame_iteration s Qz34d.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))s Qz34d.finish_body fin) in Inside.
destruct(reach_first _ _ _ _ Inside) as [(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s (panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq frame_step_select frame_finish_select)(before_selection s) Qz34d.finish_body fin) in More.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _ (frame_step_no_finish (before_selection s) fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(selection_before_finish _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected) C).
destruct(cleanup_reaches_epilogue mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(choose_child_data ep fin (eq_trans(evaluate_code_invariant _ _ _ _ Run) Cm) Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma finish_entry_current_record {F}(s fin:state 64 F):
code s=guest_table ->reached frame_iteration s Qz34d.finish_body fin ->
FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply finish_entry_current_key;auto. Qed.

Import Qzf4e Qz2b8 Qz2b7.
End Qz13ad.

Module Qz13ae.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz95b Qz965 Qz7e Qze5 Qz2cb Qz63 Qz5 Qz3 Qzdb Qz1.

Open Scope N_scope.
Local Opaque evaluate.

Definition fresh_logs_above {F}(s:state 64 F)ev(a:word 64):Prop:=
exists l data,
w2n a<w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev /\
gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 8=panSem.Word(n2w 0) /\gas_cell s l 16=panSem.Word(n2w 4).

Lemma fresh_logs_separate_cell {F}(s:state 64 F)ev a:
fresh_frame_logs s ev ->
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->w2n a<w2n data) ->
fresh_logs_above s ev a.
Proof.
intros(l & data & _ & Buf & Header & List & Data & Count & Capacity)Earlier.
exists l,data;exact(conj(Earlier l data List Data)(conj Buf(conj Header(conj List(conj Data(conj Count Capacity)))))).
Qed.

Local Example append_decl:
FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem first_log_append_keeps_cell {F}(s t:state 64 F)args body ls rt ev a ret:
code s=guest_table ->Qz7e.entry_call s(strlit "log_append")args body ls rt ->
(exists owner value,args=[owner;value] /\eval s owner=Some(ValWord ev)) ->
frame_record ev ->fresh_logs_above s ev a ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Entry (owner & value & -> & Owner)Record
(l & data & Below & Buffer & Header & List & Data & Count & Capacity)Run.
destruct Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP]in Args;rewrite Owner in Args.
destruct(eval s value)as[val|]eqn:Read;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,append_decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shapes);apply bool_decide_spec in Shapes.
assert (Scalar:One=shape_of val).
{ inversion Shapes as[|? ? ? ? ? Tail];subst.
inversion Tail;subst;assumption. }
destruct val as[[log]|fields|name fields];cbn[shape_of]in Scalar;try discriminate Scalar.
lazymatch type of Run with evaluate(_,?en)=_=>set(callee:=en)in Run end.
assert(E:has_word callee(strlit "e")ev).
{ unfold callee,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Log:has_word callee(strlit "log")log).
{ unfold callee,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Spare:w2n(n2w 0:word 64)<w2n(n2w 4:word 64))by(change (0<4);lia).
refine(append_with_spare_slot callee t ev log l data(n2w 0)(n2w 4)ret
Code E Log List Data Count Capacity Spare Run a _ _).
- intro Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (destruct Record as(_ & Room & _);
unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia.
Qed.
End Qz13ae.

Module Qz13af.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz13ae Qz965 Qz469 Qz322 Qze5 Qz2cb Qzdb Qz63 Qz5 Qz3.

Open Scope N_scope.




Lemma fresh_log_fields_memory_frame {F}(s t:state 64 F)ev a:
frame_record ev ->fresh_logs_above s ev a ->
(forall cell,w2n a < w2n cell ->memory t cell=memory s cell) ->
fresh_logs_above t ev a.
Proof.
intros Record (l & data & Below & Buffer & Header & List & Data & Count & Capacity) Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold gas_cell in *;repeat rewrite Keep by (rewrite frame_address by lia;lia);auto.
Qed.

Definition fresh_log_field_region (ev cell:word 64):Prop:=
w2n cell<w2n ev \/cell=(ev+n2w 88)%w.

Lemma fresh_log_fields_memory_frame_bounded {F}(s t:state 64 F)ev a:
frame_record ev ->fresh_logs_above s ev a ->
(forall cell,w2n a < w2n cell ->fresh_log_field_region ev cell ->memory t cell=memory s cell) ->
fresh_logs_above t ev a.
Proof.
intros Record (l & data & Below & Buffer & Header & List & Data & Count & Capacity) Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold gas_cell in *;repeat rewrite Keep by
first[rewrite frame_address by lia;lia|right;reflexivity|left;rewrite frame_address by lia;lia];auto.
Qed.
End Qz13af.

Module Qz13b0.
Import Base.
Import words.
Import panSem.
Import Qz38f Qz6d0 Qz13ae Qz13af Qze5 Qz7e Qz17 Qz51 Qzc Qz10 Qz2a3 Qz5 Qz3.

Open Scope N_scope.

Theorem returning_preparation_keeps_fresh_logs {F}(u s:state 64 F)ev a:
code u=guest_table ->frame_record ev ->fresh_logs_above u ev a ->
(forall en z value,reached preparation u depth_prepare en ->
memory_globals en=memory_globals u ->evaluate(depth_prepare,en)=(Some(panSem.Return value),z) ->
forall cell,w2n a<w2n cell ->fresh_log_field_region ev cell ->memory z cell=memory en cell) ->
evaluate(preparation,u)=(None,s) ->fresh_logs_above s ev a.
Proof.
intros Code Record Logs Depth Run.
destruct(Qz10.source_work_total statement_steps preparation u)as(cost & Work).
destruct(normal_preparation_mapped_trace u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- exact(fresh_log_fields_memory_frame u s ev a Record Logs
(fun cell _=>f_equal(fun m=>m cell)(f_equal fst Same))).
- apply(fresh_log_fields_memory_frame_bounded u s ev a Record Logs).
intros cell Later Region.
rewrite(f_equal fst Out:memory s=memory z),<-(f_equal fst In:memory en=memory u).
exact(Depth en z value Visit In Call cell Later Region).
Qed.
End Qz13b0.

Module Qz13b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.




Definition depth_prepare_outcome_cells {F}(en:state 64 F)a:Prop:=
forall site f args s body ls rt result z,
depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site s ->Qz7e.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(result,z) ->finish_or_error result ->
memory z a=memory s a.




Local Lemma active_store_keeps_lower {F}(s t:state 64 F)ev a off value:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->off<=216 ->w2n a<w2n ev+off ->
evaluate(Store(gas_addr(strlit "ev")off)value,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map Current (Room & Cells) Off Below Run.
assert(Later:w2n ev+off<=w2n(ev+n2w off)%w)by(rewrite frame_address by lia;lia).
exact(store_above s t _ _ _ (w2n ev+off)Map(gas_address_eval s _ ev off Current)Later Run a Below).
Qed.

Theorem depth_prepare_outcome_keeps_log_cell {F}(en t:state 64 F)ev msg ret a:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->
w2n msg+176<=scratchStart ->scratchStart<=w2n a ->w2n a<w2n ev+192 ->
depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Map Active Message Cells MsgFit Above Below Calls Run.
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(active_store_keeps_lower s z ev a 200 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* rewrite(active_store_keeps_lower s z ev a 192 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.




Import Qz13af Qz13ae.
End Qz13b1.

Module Qz13b2.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ad Qz4ab Qz4ae.
Import Qz4bd Qz38f Qz4d Qz4c Qz10.
Import Parameters.
Import Qz1a3 Qz9d5 Qz9c1 Qzeac Qzd8f Qz6c1 Qz73e Qz865 Qz60f Qz62f Qz437 Qz5f Qz869.
Import Qz6d0 Qzeba Qz4b9.
Import Qz6d1 Qz4ac Qz71 Qz968 Qz965 Qz13ae Qz13af Qz13b0 Qz13b1 Qzdb Qze5 Qz2cb.







Local Example depth_prepare_keeps_active_pair:
keeps_key(strlit "ev")leaves_active depth_prepare=true /\
keeps_key(strlit "cur_cont")leaves_active depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma preparation_keeps_key_when_returning {F}(u s:state 64 F)key:
code u=guest_table ->
forallb(Qz2f5.entry_ok key leaves_active)(functions guestAst)=true ->
keeps_key key leaves_active depth_prepare=true ->
evaluate(preparation,u)=(None,s) ->FLOOKUP(globals s)key=FLOOKUP(globals u)key.
Proof.
intros Code Closed Keep Run.
destruct(Qz10.source_work_total statement_steps preparation u)as(cost & Work).
destruct(normal_preparation_mapped_trace u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals s=globals u);reflexivity.
- rewrite(f_equal snd Out:globals s=globals z).
rewrite(run_keeps_key key leaves_active Closed(depth_prepare,en)Ce Keep _ _ Call).
change(FLOOKUP(globals en)key=FLOOKUP(globals u)key).
rewrite(f_equal snd In:globals en=globals u);reflexivity.
Qed.










Import Qz6db Qz6da Qz444.

Local Lemma returning_depth_scratch_cap {F}(en z:state 64 F)value cap:
code en=guest_table ->scratch_order cap(globals en) ->
evaluate(depth_prepare,en)=(Some(panSem.Return value),z) ->scratch_order cap(globals z).
Proof.
intros Code Order Run.
assert(Marks:before_depth_marks en cap 0).
{ intros s sh tail Path _;exact(depth_reached_order en s cap _ Code Order Path eq_refl). }
exact(depth_post en cap 0 Code Marks (depth_prepare,en)(reached_root _ _)
depth_locally_safe _ _ Run Logic.I (N.le_0_l _) Order).
Qed.

Local Lemma returning_preparation_scratch_cap {F}(s t:state 64 F) cap:
code s=guest_table ->scratch_order cap(globals s) ->
evaluate(preparation,s)=(None,t) ->scratch_order cap(globals t).
Proof.
intros Code Order Run.
destruct(Qz10.source_work_total statement_steps preparation s)as(cost & Work).
destruct(normal_preparation_mapped_trace s t cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals t=globals s);exact Order.
- rewrite(f_equal snd Out:globals t=globals z).
apply(returning_depth_scratch_cap en z value cap Ce);[rewrite(f_equal snd In:globals en=globals s);exact Order|exact Call].
Qed.

Theorem timed_prepared_scratch_cap {F}(start x:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start process_launch_tail x ->
exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
scratch_order(w2n rec)(globals x).
Proof.
intros Code At.
destruct(timed_snapshot start x Code At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s Code Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & Msg & InData & OutData & Path & Prep).
pose proof(path_code _ _ Code _ _ Enter)as Cf.
destruct(frame_open_record_order frame done_ ret Cf Run)as(_ & rec & Cur & Cap).
pose proof(path_code _ _ Code _ _ Path)as Cu.
assert(U:globals u=globals done_)by exact(f_equal snd OutData).
assert(P:scratch_order(w2n rec)(globals s)).
{ exact(returning_preparation_scratch_cap u s _ Cu ltac:(rewrite U;exact Cap)Prep). }
pose proof(preparation_keeps_key_when_returning u s (strlit "cur_cont") Cu
(proj2 active_writer_table)(proj2 depth_prepare_keeps_active_pair)Prep)as Current.
assert(G:globals x=globals s).
{ destruct(store_keeps_bindings _ _ _ _ Store)as(_ & SameStore).
exact(eq_trans SameStore(f_equal snd Same)). }
exists rec;rewrite G;split;[rewrite Current,U;exact Cur|exact P].
Qed.
End Qz13b2.

Module Qz13b3.
Import Qz9ff.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a1 Qzf4c Qzf47 Qz34d Qz455 Qzf4d Qz1d Qz4be Qz7e Qz19d Qz2ff Qz17 Qz5 Qz3 Qz1c5 Qz1c2 Qz1 Qzdb Qz4b Qz50 Qz1c1 Qz1bf Qz46 Qz4d1 Qz516 Qzf43 Qz2c4 Qzf Qz1c6 Qzd8a Qz2f0 Qz22 Qz2b2 Qzf46 Qz13a2 Qz2f5 Qz352 Qzf4e Qz1a3 Qz2a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13a3 Qz2e3 Qz2dc Qz850 Qz2cd Qz84e Qz2ce Qzd8a Qz2e4.
Import Qz13ad Qz44d Qz31c Qz60f Qz94a Qz34b Qz150 Qz1100 Qz63b Qz2b7 Qz44f.

Import Qz452 Qz453 Qz431 Qz31f Qz454 Qz139f Qz151 Qz13a4 Qz455 Qz440 Qz2f4 Qz444 Qz117c Qz6d1 Qz4ac Qzee9 Qz942 Qz1c2 Qz7f Qz436 Qz2c4 Qz7e Qz703 Qz13b2 Qz947 Qz322 Qze5 Qz49 Qz2a5.
Local Example root_start_cap:
excludes_site sp_unsafe neutral Qz322.start_call=true /\check_live false Qz322.start_call=true /\directly_safe Qz322.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:
forallb(fun k=>call_global_check k(preserves_key k 18)Qz455.epilogue_call)
[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem driver_initial_cursor {F}(start head:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start driver head ->ordered_record_globals(globals head).
Proof.
intros C At;destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & _ & _ & Xt & Run & End).
destruct(timed_prepared_scratch_cap start x C Xt)as(rec & Cur & Order).
pose proof(path_code _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex & Live & Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz322.start_call,x) Cx eq_refl _ _ Run);exact Cur.
- exact(cap_run Qz322.start_call x y (w2n rec) None Cx Ex Live Safe Order Run I).
Qed.

Lemma finish_entry_cursor_key {F}(s fin:state 64 F) key:
List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->
code s=guest_table ->reached frame_iteration s Qz34d.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))s Qz34d.finish_body fin) in Inside.
destruct(reach_first _ _ _ _ Inside) as [(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s (panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq frame_step_select frame_finish_select)(before_selection s) Qz34d.finish_body fin) in More.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _ (frame_step_no_finish (before_selection s) fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(selection_before_finish _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected) C).
destruct(cleanup_reaches_epilogue mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(choose_child_data ep fin (eq_trans(evaluate_code_invariant _ _ _ _ Run) Cm) Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(full_globals_sound key _ (preserves_key_sound key 18)Qz455.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End Qz13b3.

Module Qz13b4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz45c Qz45d Qz2f5 Qz352 Qz1bf Qz251 Qz2dd Qz250 Qz1c2 Qz1c5 Qz5 Qz3 Qz7e Qz19d Qz50 Qz90 Qzc Qz10 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4ac Qz6d1 Qz2f6 Qz440 Qzee9 Qz942 Qz31a Qz43e Qz444 Qz2f4 Qz90 Qz323 Qz316 Qz13a0.
Definition cursor_route_ok n:=match dispatch_route(n2w(N.of_nat n))dispatcher with
|Some(_,Some p)=>excludes_site sp_unsafe neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)arena_fields
|_=>false end.
Example classified_cursor_routes:
forallb(fun n=>activation_opcode(N.of_nat n)||cursor_route_ok n)opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_dispatch_cursor {F}(s t:state 64 F)(b:word 8)r:
code s=guest_table ->has_word s(strlit "op")(w2w b:word 64) ->activation_opcode(w2n b)=false ->
ordered_record_globals(globals s) ->evaluate(dispatcher,s)=(r,t) ->heap_resumes r ->ordered_record_globals(globals t).
Proof.
intros C Op Ordinary (rec & Cur & Order) Run Res.
assert(Lim:w2n b<256)by exact(w2n_lt b).
assert(Ok:cursor_route_ok(N.to_nat(w2n b))=true).
{ assert(In:List.In(N.to_nat(w2n b))opcode_bytes)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))classified_cursor_routes _ In)as Q;change(activation_opcode(N.of_nat(N.to_nat(w2n b)))||cursor_route_ok(N.to_nat(w2n b))=true)in Q;now rewrite N2Nat.id,Ordinary in Q. }
unfold cursor_route_ok in Ok;rewrite N2Nat.id in Ok.
destruct(dispatch_launch_leaf s(w2n b)Lim Op)as(n & body & Path & Same & _);rewrite Path in Ok.
apply andb_true_iff in Ok as[Both Keys];apply andb_true_iff in Both as[Ex Live].
exists rec;split;[rewrite(ordinary_dispatch_pointer s t b r C Op Ordinary Run);exact Cur|].
rewrite Same in Run;exact(cap_run body s t(w2n rec)r C Ex Live ((proj1(forallb_forall _ _))Keys) Order Run Res).
Qed.

Import Qzf Qz1c6 Qz31f Qz1a3 Qz13b3 Qzf43 Qz2c4 Qz703 Qz2a3.
End Qz13b4.

Module Qz13b5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f5 Qz352 Qz461 Qz466 Qz1097 Qz2f4 Qz45b Qz45f Qz51 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz31f Qz12c7 Qz1a2 Qz90 Qz1 Qz2ff Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz139f Qz6d1 Qz4ac Qz43e Qz440 Qz2f6 Qz942 Qzee9 Qz444 Qz31a Qz2a5.
Definition cursor_leaf p:=cont_stable p &&excludes_site sp_unsafe neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)arena_fields.
Fixpoint cursor_callee fuel f:bool:=if bool_decide(f=strlit "frame_open" \/ f=strlit "alloc") then true else
match FLOOKUP guest_table f with Some(_,(p,_))=>
match fuel with O=>cursor_leaf p |S d=>invariant_check cursor_leaf(cursor_callee d)p end|None=>false end.



Section Activation.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Let P(s:state 64 F):=ordered_record_globals(globals s).










End Activation.

Import Qz1c5 Qz251 Qz13b4 Qz13b3 Qz250 Qz2dd Qz1bf Qz1c2 Qzc Qz10 Qz1c6 Qzf Qz2c4 Qz703 Qz31f Qzf43 Qz2a3.
End Qz13b5.

Module Qz13b6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13b5 Qz352 Qz19d Qzf3a Qz13b3 Qz6d1 Qz9ff Qz454 Qz2c1 Qzf Qz1c6 Qz2c4 Qz1c5 Qz50 Qz5 Qz7e Qz31f Qzf43 Qz703 Qz2a3 Qz1d Qz34d Qz2f6 Qz440 Qzee9 Qz2f5 Qz942 Qz2f4 Qz444 Qz1 Qz43e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3 Qzfa4 Qz940 Qz461 Qz45f Qz45b Qz347 Qz349 Qz2f5 Qz9ff Qzfcd Qz93e Qz944 Qz6d1 Qz4ac Qz31a Qz2a5 Qz3c Qz7f Qz63 Qz51 Qz49 Qz46.
Import lemmas.



Local Definition frame_call:=release_call(strlit "frame_mem_release")(frame_operand continuation_pair).



Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=ordered_record_globals(globals s).
Let keeps:=preserves_phrase finish_body en P.
Hypothesis C:code en=guest_table.








Definition pop_order_at:=forall s old v,
reached finish_body en finish_pop_cont s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->
eval s (panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->
exists prev,v=ValWord prev /\w2n old<=w2n prev.



Local Lemma ordered_pop:pop_order_at ->keeps finish_pop_cont.
Proof.
intros Pop s r t At (old & Cur & fp & sp & Fp & Sp & Range) Run Flow.
rewrite evaluate_eqn in Run;cbn [finish_pop_cont evaluate_body] in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as <- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev & -> & Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as <- <-;contradiction];injection Run as <- <-;exists prev;split.
- cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.









End Writes.

Import Qz60f Qz2f7 Qz703 Qz63b Qzf43 Qz2c4 Qz1a3 Qz2a3.
End Qz13b6.

Module Qz13b7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.

Import Qz984.
Import Qz986 Qz437 Qz865 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5.

Import Qz1223 Qz1222 Qz1100 Qz84d Qz850 Qz60f Qz1a3 Qz2a3 Qz2f0.
Import Qz1224 Qz2e3 Qz251 Qz2cd.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13b5 Qz13b6.
Import Qz949 Qz463.
Definition timed_credit_bound {F}(start:state 64 F) credit:=forall lower,
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall h,lower<=clock h+1 ->reached Qz1d.entry_call start driver h ->
exists n,reflected_potential 1 h=Some n /\n<=credit.

Lemma structural_credit_bound {F}(start:state 64 F):timed_root_structure start ->timed_credit_bound start word_root_cap.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(root_structure_potential h Root)as(n & Pot & Max);exists n;split;[|exact Max].
destruct Root as(ev & rec & E & R & K).
assert(Chain:spill_chain h ev rec [(ev,rec)])by(now constructor).
assert(Eq:chain_weight h [(ev,rec)]=n).
{ apply(potential_determined h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold reflected_potential,active_pointer;rewrite E,R;cbn [ValWord].
rewrite(read_frames_complete _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite metered_value_eq,Eq.
Qed.
End Qz13b7.

Module Qz13b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd18 Qz9ed Qz436.
Import Qz9b7.
Local Definition witness_tail(p:prog 64):bool:=match p with
|DecCall k _ f _ (panLang.Return (Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k)
|_=>false end.
Definition before_witness_read:=outside_names(map strlit ["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:
forallb(cut_entry tail_marker witness_tail before_witness_read)(functions guestAst)=true /\
before_cut tail_marker witness_tail before_witness_read Qz1d.entry_call=true /\
before_cut tail_marker witness_tail before_witness_read after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_witness_workspace_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read sys ->
reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)nibble_key=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n sponge_frontier<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End Qz13b8.

Module Qz13b9.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qz9e3 Qzd19 Qzd0d Qz9b7 Qz6cb Qz39b.
Import Qz5f2 Qzb19 Qz191 Qz975 Qzd15 Qz2f4.
Section BeforeTarget.
Variable key:mlstring.
Variables (allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qz2f5.entry_ok key allow)(functions guestAst)=true.
Fixpoint prefix_keeps_key(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>prefix_keeps_key q
|Seq a q=>keeps_key key allow a &&prefix_keeps_key q
|DecCall _ _ f _ q=>allow f &&prefix_keeps_key q
|_=>false end.
Lemma caller_prefix_key {F} goal (u:state 64 F)p s:
caller_path mark goal u p s ->code s=guest_table ->prefix_keeps_key p=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(run_keeps_key key allow Closed (a,s) C A _ _ H0).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(run_keeps_key key allow Closed (pc,set_locals ls(dec_clock s)) C (allowed_callee key allow Closed _ _ _ _ _ _ C H0 A) _ _ H1).
Qed.
End BeforeTarget.
Definition predecode_names:=Eval vm_compute in grow_preparation 14 [strlit "ws_account_leaf";strlit "alloc"].
Definition predecode_member f:=existsb(fun g=>bool_decide(f=g))predecode_names.
Definition ws_optional:=function_body guestFn_ws_get_account_optional.
Example predecode_key_checks:
forallb(Qz2f5.entry_ok(strlit "scratch_ptr")predecode_member)(functions guestAst)=true /\
prefix_keeps_key(strlit "scratch_ptr")predecode_member decode_seq_mark ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition below_wrapper f:=ws_member f &&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:
forallb(excluded_entry decode_seq_mark below_wrapper)(functions guestAst)=true /\
checked_spine decode_seq_mark below_wrapper ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma witness_decoder_scratch_pointer {F}(s u:state 64 F):
code s=guest_table ->reached after_block_read s decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(witness_sole_parent decode_site decode_seq s u decode_call (proj1 decode_sources) eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & z & Bad & _)];[discriminate Bad|inversion Bad].
Qed.
End Qz13b9.

Module Qz13ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz6ca Qz9b7 Qz6c5 Qz2f4 Qz39b Qz45b Qz7 Qz3fa Qz3fc Qz17 Qz63 Qz4c6 Qz19d Qz31f Qz7e Qz484 Qz5 Qz1d Qz6a2 Qz436 Qz1a3.

Open Scope N_scope.

Example only_witness_hash:excludes_site other_dispatch_hash dispatch_member after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached after_block_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C only_witness_hash At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.

Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem witness_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_block_read en ->
reached after_block_read en p s ->calls_here p(strlit "keccak256")args ->Qz7e.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qz13ba.

Module Qz13bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz975 Qz9b7 Qz2f5 Qz97b Qz6c5 Qz437 Qz22 Qz39b Qz983 Qz97e Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz1a3 Qz5 Qz162 Qz45b Qz97c Qz1d Qz1a2 Qzd0d Qzd17 Qz13ba Qz4b Qzd19.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Theorem reached_witness_high_cell input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(witness_hash_invocation_frame start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(witness_decoder_scratch_pointer st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qz13bb.

Module Qz13bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz9b7 Qz3 Qz4ac Qz319 Qz2f4 Qz441 Qz316 Qz43b Qz431 Qz444 Qz43a Qz17 Qz942 Qz63 Qz43c Qz2ee Qz19d Qz7e Qz5 Qzee9 Qz117c Qz1d Qz434 Qz4b.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_scratch_checker:
excludes_site sp_unsafe neutral prologue=true /\
check_live false prologue=true /\directly_safe prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table.

Theorem prologue_witness_scratch_cap {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached prologue en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & _ & _ & _ & Mark).
destruct prologue_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order prologue en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.

Theorem reached_account_witness_heap {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start after_block_read st ->heap_in_range st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_ & Writers & Init & First & Mark).
exact(source_heap_region start st observe_account_witness after_block_read Map Base Writers Init
eq_refl eq_refl First Mark Visit).
Qed.
End Qz13bc.

Module Qz13bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz9b7 Qz3 Qz4ac Qz319 Qz2f4 Qz441 Qz316 Qz43b Qz431 Qz444 Qz43a Qz17 Qz942 Qz63 Qz43c Qz2ee Qz19d Qz7e Qz5 Qzee9 Qz117c Qz1d Qz434 Qz4b.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz9e5 Qz2f5 Qz13b8 Qz13bb Qz13bc Qz60f Qz5f2 Qzd6c Qz22 Qz437 Qz43d Qz1d Qz316 Qz436 Qz5 Qz1a3.
End Qz13bd.

Module Qz13be.
Import Qz869.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz60f Qz94a Qz850 Qz1100 Qz93b Qz865 Qz7e Qz19d Qz1a3 Qz5f Qz22 Qz437 Qz1c6 Qz1c5 Qz2c4 Qzf43 Qz2c1 Qzf47 Qz34d Qzf4c Qz44d Qz455 Qzf4d Qzf3f Qzf3a Qz4d1 Qz516 Qz5f2 Qz349 Qz44e Qz451 Qz50 Qz17 Qz2ff Qz5 Qz3 Qz4be Qz352 Qz34b Qz2a3 Qz31c Qz44b Qzdb Qz1 Qz7f Qzd8a Qzf Qz51 Qz2f5 Qz355.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import Qz863 Qz2f7 Qze5 Qz843 Qz46 Qz2b2 Qz4b Qz13ad Qz13bd Qz63b Qz2f0 Qz13b3 Qzec9 Qz947 Qz322 Qz34b Qz93b Qz13b2 Qzd8c.
(* The guard only asks about an allocated frame while run_frames is about to execute its body. *)
Definition saved_words_check (sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&frame_order_check sp fp.
Definition executing_record {F}(s:state 64 F):=exists ev rec,
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
(gas_cell s rec 16=Word(n2w 0) \/saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true).
Definition executing_frame_records {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
forall head pre,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->executing_record pre.
Lemma saved_words_valid sp fp:saved_words_check sp fp=true ->
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Proof. unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;tauto. Qed.
End Qz13be.

Module Qz13bf.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13be Qz1100 Qz463 Qzf Qzf43 Qz703.
Theorem driver_record_geometry input ctxt s0 k lower head ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start driver_body head ->lower<=clock head+1 ->
active_child head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & _ & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz322.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz322.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) Ev)as(r & Fr & Ptr & Low & Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as <-;auto.
Qed.

Lemma executing_record_globals_memory {F}(s t:state 64 F):
memory t=memory s ->globals t=globals s ->executing_record s ->executing_record t.
Proof.
intros M G(ev & rec & E & R & Fr & Lo & Gap & Valid);exists ev,rec;unfold active_child,gas_cell in *;now rewrite M,G.
Qed.

Theorem executing_record_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->executing_record(initial_frames head).
Proof.
intros D start U P At Time(ev & rec & Ev & Cur & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr & Lo & Gap).
apply(executing_record_globals_memory head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.

Definition executing_record_steps {F}(start:state 64 F) lower:=forall head x y,
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->executing_record x ->executing_record y.

Theorem seeded_executing_records input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
timed_driver_meter start ->
(forall lower,unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
executing_record_steps start(lower+1)) ->executing_frame_records start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots (lower+1) U P head T At)as(n & Credit).
exact(executing_record_seed input ctxt s0 k lower head D U P At ltac:(lia)(singleton_meter_structure head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End Qz13bf.

Module Qz13c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz5 Qz7e Qz50 Qz1c5 Qz1bf Qz1c6 Qzf Qz2a3 Qzf43 Qz2c4 Qzf46 Qz4be Qz4d1 Qz5f2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_ & ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof.
intros R.
repeat lazymatch type of R with
| _ => first[
lazymatch type of R with follows_route _ _ ?src _ _ => let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in
destruct R as(q & u & Child & Edge & R);injection Child as <-;
assert(E:state_frame u=state_frame src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])
end |fail 1]
end.
destruct R as(_ & ->);congruence.
Qed.
End Qz13c0.

Module Qz13c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qzf43 Qz11aa Qz11a8 Qzedc Qz7f.
Import Qz11ab Qz11ad.
Import Qz11af Qz4b.
Import Qz11b0.
Import Qz62f Qz60f Qz9ff Qz5f.
Lemma buffer_prefix_reached {F}(s x:state 64 F):driver_prefix s x ->reached driver s frame_loop x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply reaches_frame_loop|].
destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))].
Qed.
End Qz13c1.

Module Qz13c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qzedb Qz1218 Qzef7.
Import Qz1219 Qzede Qzf21 Qzf20 Qzf61.
Lemma suspended_location (parent child rec addr:word 64):frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros (_ & Roof & _) Gap Above [(i & [<-|[<-|[]]] & ->)|(i & [<-|[<-|[<-|[]]]] & ->)];
change(w2n parent+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_stack_push {F}(s t:state 64 F)child rec parent r:
mapped s ->frame_record child ->frame_record parent ->active_child s child ->placed_stack s child ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->bank_excludes_record s child rec ->
holds(suspended_output parent rec)(memory s) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
Rec Parent (base' & cap' & top' & B' & C' & Hi' & Below & Apart) Packet Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(suspended_location parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->away_stack_fields child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _ (memory s)(memory t));[|exact Packet]].
intros addr In;apply(returning_stack_push_frame s t child base cap sp rv M Fc Ev B S C Room (proj2 Limit) ltac:(pose proof(w2n_lt child);lia)Width Run).
* specialize(Loc addr In);unfold outside_interval;lia.
* exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia)Width Run)as(Keep & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
split;[apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz13c2.

Module Qz13c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qzedb Qz1218 Qzef7.
Import Qz1219 Qzede Qzf21 Qzf20 Qzf61.
Import Qz13c2 Qzedf Qzdef Qz31f Qz64.
Lemma suspended_scalar_writes {F}(s t:state 64 F)child parent rec offsets:
frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep (base & cap & top & Base & Cap & Top & Order) Packet.
assert(Header:forall j,List.In j [8;232] ->gas_cell t child j=gas_cell s child j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;destruct(Fields i I)as(B & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(suspended_location parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma suspended_slot_helper {F}(s t:state 64 F)f args p ls rt child rec parent r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s child ->frame_record child ->frame_record parent ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(suspended_scalar_writes s t child parent rec mark_safe_slots Fc Fp Gap Above).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en child _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:
mapped s ->active_child s child ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s child 16 M Fc Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t child sp rv Ev Read Run)as(G & H & W).
apply(suspended_scalar_writes s t child parent rec [16] Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(pop_exception_memory s t tag ex (proj1 M)Run)as Eq.
split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz13c3.

Module Qz13c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Lemma suspended_phrase_flow {F}stmt(s t:state 64 F)ev rec parent fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->startup_stack s ev rec ->bank_excludes_record s ev rec ->holds(suspended_output parent rec)(memory s) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(suspended_slot_helper x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->;exact(suspended_pop (set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width);exact(suspended_stack_push (set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End Qz13c4.

Module Qz13c5.
Import Qz5.
Import Qz843.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13be Qz2cb Qz2cf Qz251 Qz46 Qze5 Qzd8a Qzdb Qz2ff Qz17.
Open Scope N_scope.

Lemma executing_inside_frame {F}(s t:state 64 F):
executing_record s ->(forall ev,active_child s ev ->frame_record ev ->inside_frame_effect s t ev) ->
executing_record t.
Proof.
intros (ev & rec & E & R & Fr & Lo & Gap & Valid) Eff.
destruct(Eff ev E Fr)as(Ev & Cur & Cells).
assert(K:forall off,off<104 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound;apply Cells;left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.




Import Classical.
Import panProps.
Import Qzed0 Qz13bf Qz2df Qz2b2 Qz2da Qz2d9 Qz1 Qz2dd Qz2d1 Qz1c5 Qz1c2 Qz1bf Qz50.
Local Opaque evaluate guest_table guestAst.
Lemma executing_exception_body {F}(s t:state 64 F) err rv:
mapped s ->empty_word s ->executing_record s ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_record t.
Proof.
intros M Empty (ev & rec & E & R & Fr & Lo & Gap & Valid) Err Run.
destruct(exception_frame_keys s t ev rec err rv [strlit "ev";strlit "cur_cont"] eq_refl
M Empty E R Fr Gap Err Run)as(Keys & Cells).
assert(K:forall off,off<104 ->off<>32 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn [List.In] in I;intuition lia).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.





Import Qz1d Qzf43 Qz703 Qz7e Qz19d Qz1a3 Qzf Qz2f0 Qz1c6 Qz2c4 Qz2a3 Qz22 Qz10 Qzc.
End Qz13c5.

Module Qz13c6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2f5 Qz44f.
Open Scope N_scope.
Definition preserves_empty_key (f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")preserves_empty_key)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_prefix_empty {F}(s t:state 64 F) r:code s=guest_table ->evaluate(creation_finish_prefix,s)=(r,t) ->
FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(run_keeps_key _ _ empty_key_call_graph (creation_finish_prefix,s) Code eq_refl r t Run). Qed.
End Qz13c6.

Module Qz13c7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f5 Qz352 Qz461 Qz466 Qz1097 Qz2f4 Qz45b Qz45f Qz51 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz31f Qz12c7 Qz1a2 Qz90 Qz1 Qz2ff Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz139f Qz6d1 Qz4ac Qz43e Qz440 Qz2f6 Qz942 Qzee9 Qz444 Qz31a Qz2a5.
Import Qz13c5 Qz13bf Qz13be Qz2bf Qz2b8 ProtectedGlobal Qz2cb Qz2cf Qze5 Qzd8a.
Definition record_offsets_ok:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition record_leaf p:=frame_writes(fun _=>false)record_offsets_ok p &&Qz2b8.checked_writes p &&
globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint record_callee fuel f:bool:=if bool_decide(f=strlit "stack_pop") then true else match FLOOKUP guest_table f with Some(_,(p,_))=>
match fuel with O=>record_leaf p |S d=>invariant_check record_leaf(record_callee d)p end|None=>false end.


Import Qz4e9 Qz1a8 Qz4fa Qz2e4 Qz152 Qzdb.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma same_record (x y:state 64 F):memory_globals y=memory_globals x ->@executing_record F x ->executing_record y.
Proof. intro Eq;exact(executing_record_globals_memory x y (f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma record_leaf_sound p:record_leaf p=true ->preserves_phrase root start executing_record p.
Proof.
intros Check s r t At Rec Run Flow;unfold record_leaf in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr & Valid) & Cur).
pose proof(path_code _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F (fun _=>false))by(intros key f H;discriminate H).
apply(executing_inside_frame s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _ (NoG _) p (writes_keep_pointer _ _ _ Wr) s t r C Run).
- split;[exact(globals_check_sound _ _ (NoG _) p Cur s t r C Run)|].
intros a Out;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i record_offsets_ok ->a<>(ev+n2w i)%w).
{ intros i I;apply separated_live_slot;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv [record_offsets_ok List.In] in I;intuition lia. }
pose proof(frame_slots_separate p s ev _ _ a C Active (NoG _) ltac:(intros f vs b ls rt H;discriminate H) Wr Sep)as Safe.
exact(run_memory_cell p s a C Safe (p,s)(reached_root _ _) Valid r t Run).
Qed.
Local Lemma pop_record site args:preserves_invocation root start executing_record site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock s)) in *.
assert(Re:executing_record en)by(exact(executing_record_globals_memory s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(executing_inside_frame en z Re);intros ev E Fr.
destruct(gas_cell en ev 16)as[sp]eqn:S.
pose proof(scalar_frame_access en ev 16 M Fr ltac:(vm_compute;reflexivity) eq_refl)as D.
destruct(stack_pop_frame en z ev sp v E (frame_slot_read en ev 16 sp E D S) Run)as(G & _ & Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply separated_live_slot;[exact Out| |lia].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(same_record en z (pop_exception_memory en z tag exn (proj1 M) Run) Re).
Qed.
Local Lemma record_call fuel site f args:record_callee fuel f=true ->calls_here site f args ->
preserves_invocation root start executing_record site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[record_callee]in Good;
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply pop_record.
all:destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good];
intros s b ls rt r z At Prior Enter Run Flow;pose proof(path_code _ _ Code _ _ At)as C;
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(record_leaf_sound body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
- exact(invariant_check_sound root start executing_record same_record _ _ record_leaf_sound IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
Qed.
End Sound.





Import Qz13c6 Qz251 Qz1c5 Qz1c2 Qz2dd Qz2df Qz2b2.
End Qz13c7.

Module Qz13c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzeda Qzed9 Qzed4 Qz4f8.
Import Qzf20 Qzf21 Qzf1e Qzedb Qze5 Qz64.
Import Qz2e4 Qzf1f Qzf24 Qzf60 Qz2da Qz4ab Qzd8c.
Import Qzfae Qz13be Qz13bf Qz843 Qzd8a Qz2cb Qz352.
Local Opaque evaluate guest_table guestAst.
Theorem push_continuation_cells {F}(s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->
stack_beside_rec s ev rec ->
(forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall off,off<64 ->gas_cell t rec off=gas_cell s rec off.
Proof.
intros M Fr Ev Gap (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & B' & C' & Side) Cursor Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:frame_record ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:away_stack_fields ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run a).
* unfold outside_interval;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem push_executing_record {F}(s t:state 64 F)r:
mapped s ->executing_record s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->executing_record t.
Proof.
intros M (ev & rec & E & R & Fr & Lo & Gap & Valid) Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack & Beside & Cursor).
pose proof(push_continuation_cells s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys & CurKeys).
exists ev,rec;unfold active_child in *.
rewrite(run_keeps_key _ _ EvKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run),
(run_keeps_key _ _ CurKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.
End Qz13c8.

Module Qz13c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qzedb Qz1218 Qzef7.
Import Qz1219 Qzede Qzf21 Qzf20 Qzf61.
Import Qzfae Qz13c8 Qz13be Qz13bf.
Lemma push_preserves_bank {F}(s t:state 64 F)child rec r:
mapped s ->frame_record child ->active_child s child ->placed_stack s child ->bank_excludes_record s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->bank_excludes_record t child rec.
Proof.
intros M Fc Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart) Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
exists base,cap,top;rewrite Gl;auto 8.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8.
Qed.

Lemma bank_supplies_push {F}(s:state 64 F)ev rec:bank_excludes_record s ev rec ->
stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base & cap & top & B & C & T & Cursor & Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as <-.
Qed.
End Qz13c9.

Module Qz13ca.
Import Qz64 Qz4ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13c8 Qz13be Qz13bf Qz13c7.
Local Lemma scalar_keeps_bank {F}(s t:state 64 F) ev rec offsets:
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Off Key Cells (base & cap & top & B & C & T & Rest).
assert(H:forall j,List.In j [8;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Cells;intros i I Eq;destruct(Off i I)as(L & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma slot_bank {F}(s t:state 64 F)f args p ls rt ev rec r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->Qz7e.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Name M Ev Enter Run;apply(scalar_keeps_bank s t ev rec mark_safe_slots).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma pop_bank {F}(s t:state 64 F)ev rec r:
mapped s ->active_child s ev ->frame_record ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->
finish_or_error r ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t ev sp rv E Read Run)as(G & _ & Cells).
apply(scalar_keeps_bank s t ev rec [16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(bank_exclusion_data s t ev rec (pop_exception_memory s t tag ex (proj1 M)Run) B).
Qed.
End Qz13ca.

Module Qz13cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13be Qz13bf Qz13c7.
Local Example scalar_helpers_checked:forallb(record_callee 4)mark_slot_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Definition executing_stack_words {F}(s:state 64 F) ev rec:=startup_stack s ev rec /\bank_excludes_record s ev rec /\executing_record s.
Lemma executing_stack_writer {F} stmt (s:state 64 F) ev rec:
mapped s ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(slot_bank x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(Qz13c7.record_call stmt s M 4 site f args
((proj1(forallb_forall _ _))scalar_helpers_checked f (member_name_in _ _ Slot)) Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+ assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_bank (set_locals ls(dec_clock x)) z ev rec o Mx Ex Fr Body Good Bx).
+ exact(Qz13c7.record_call stmt s M 0 site (strlit "stack_pop") args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;split.
+ exact(push_preserves_bank en z ev rec o Mx Fr Ex St Bx Width Body Good).
+ refine(push_executing_record en z o Mx (Qz13c7.same_record x en eq_refl Px) _ Width Body Good). intros child used E' R';change(active_child x child)in E';unfold active_child in Ex,E';rewrite Ex in E';injection E' as <-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as <-.
exact(conj St (bank_supplies_push en ev rec Bx)).
Qed.

Theorem executing_stack_phrase {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->bank_excludes_record s ev rec ->executing_record s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\executing_record t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\executing_record x).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|exact(Qz13c7.same_record x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect
(executing_stack_writer stmt s ev rec M Fr) M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
Qed.
End Qz13cb.

Module Qz13cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13be Qz13bf Qz13c7.
Import Qz13cb Qz2db Qz2ce Qz13a3 Qz4ea Qz2cd Qz2cb Qz2e4.
Definition record_observation(ev rec a:word 64):=(exists off,off<64 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma observation_outside ev rec a:w2n rec+104<=w2n ev ->record_observation ev rec a ->outside_live_frame ev a.
Proof.
intros Gap [(off & L & ->)|Hi];[left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma stack_writer_cell {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->record_observation ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\memory x a=value) site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At (Words & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(frame_slots_separate p en ev _ _ a (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(run_memory_cell p en a (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4e9.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a (Away 16 ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 Mx) Body)).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ destruct(bank_supplies_push en ev rec Bank)as(Beside & Cursor).
exact(push_continuation_cells en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+ exact(push_above_frame en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem stack_phrase_cells {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall a,record_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(Qz13c7.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(stack_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz13cc.

Module Qz13cd.
Import Qz64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13be Qz13bf Qz13c7.
Import Qz13cb Qz2db Qz2ce Qz13a3 Qz4ea Qz2cd Qz2cb Qz2e4.
Import Qz13cc Qz950 Qz44e Qz1c6.
Definition observed_link ev rec a:=record_observation ev rec a /\a<>(rec+n2w 32)%w.
Lemma band_observes_link ev rec p off:
w2n rec+104<=w2n ev ->record_band ev rec p ->off<64 ->off<>32 ->observed_link ev rec(p+n2w off)%w.
Proof.
intros Gap [->|(High & Roof)] Small Diff;split.
- left;exists off;auto.
- intros Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia.
- right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma nested_link_cells root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->
(forall f,List.In f ((ev,rec)::tail) ->protected_offsets(snd f)link_offsets(observed_link ev rec)) /\
launch_cells root stack (observed_link ev rec).
Proof.
intro Nest;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & Rest) & Root & Older).
split.
- intros f [<-|In] i I.
+ apply band_observes_link;[exact Gap|left;reflexivity| |];cbv [link_offsets List.In]in I;intuition lia.
+ assert(H:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);
exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[record_offsets List.In link_offsets]in *;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply band_observes_link;try assumption;lia|].
intros p In off I;apply band_observes_link;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.

Theorem preserve_driver_chains {F}(start s t:state 64 F)root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->spill_chain s ev rec ((ev,rec)::tail) ->launch_chain start s root rec stack ->
clock t<=clock s ->(forall a,observed_link ev rec a ->memory t a=memory s a) ->
spill_chain t ev rec ((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(nested_link_cells _ _ _ _ _ Nest)as(Links & Root & Others);split.
- exact(transport_spill_links s t ev rec _ _ Spill Links Mem).
- apply(transport_launch_chain start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _ (Others p In i I)).
Qed.
End Qz13cd.

Module Qz13ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13cb Qz13be.
Definition executing_stack_state {F}(s:state 64 F) child rec:=
startup_stack s child rec /\bank_excludes_record s child rec /\executing_record s.
Lemma executing_stack_data {F}(s t:state 64 F) child rec:
memory_globals t=memory_globals s ->executing_stack_state s child rec ->executing_stack_state t child rec.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|exact(Qz13c7.same_record s t Eq P)]].
Qed.
Lemma executing_stack_exception {F}(s t:state 64 F)child rec err rv:
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_stack_state t child rec.
Proof.
intros M Fc Gap ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(executing_exception_body s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem executing_stack_frame_call {F}(s t:state 64 F)child rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t child rec.
Proof.
intros Check Fetch M Fc Gap (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z child rec).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(executing_stack_phrase leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(executing_stack_data u t child rec (f_equal (@memory_globals _)End)).
exact(executing_stack_exception entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qz13ce.

Module Qz13cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz13a3 Qz505 Qz2e4 Qz2ce Qz4ea Qze5 Qz843 Qz84e Qz96b Qz96c Qzdb Qz2cd Qz17 Qz1 Qz3 Qz2b2 Qz504 Qz5f Qz2a6 Qz2b0.
Open Scope N_scope.

Lemma older_cells_above_frame root stack ev rec tail :
nested_frames root stack ((ev,rec)::tail) ->chain_footprint tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as(Geo & _);
refine(footprint_implies _ _ _ _ (parent_cells_above parent prev older (w2n prev) Geo (N.le_refl _)))
end;intros a High;lia.
Qed.

Theorem active_bank_from_fields {F}(s:state 64 F) root stack ev rec tail base height cap scratch :
nested_frames root stack ((ev,rec)::tail) ->gas_cell s ev 8=panSem.Word base ->
gas_cell s ev 16=panSem.Word height ->gas_cell s ev 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n ev ->
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->
w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true /\
(w2n height<w2n cap ->suspended_bank_check(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(nested_frame_geometry _ _ _ Frames)as(Geo & _).
pose proof(operand_region_below ev rec tail base (w2n cap) Geo (older_cells_above_frame _ _ _ _ _ Frames) High Side)as Region.
assert(Bank:parent_result_bank s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,gas_cell s ev i=panSem.Word(load_table(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold stack_check;rewrite B,H,C,!Bool.andb_true_iff,stack_region_exact,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply suspended_bank_exact;split;[exact Bank|unfold parent_push_fits,cell_nat;rewrite H,C;cbn;lia].
Qed.
End Qz13cf.

Module Qz13d0.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz2dc Qz251 Qz1c5 Qz1c2 Qz1bf Qz2c1 Qz1c6 Qz2e1 Qz125 Qz2ce Qz2f3 Qz7e.
Import Qz4fb Qz702 Qz2e5 Qz2f0 Qz2df Qz2dd.
Import Qzc Qz250 Qz703 Qz2e2 Qz2d1 Qz2e4 Qz2e0 Qz2d3.
Import SourceSemantics.
Import Qz704 Qz70c.
Import Qz70d Qz715 Qz714 Qz713 Qz71b.
Import Qz71c Qz2e3 Qz2ce.
Lemma local_frame_debit {F}(s t:state 64 F)n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall e,event_step(dec_clock s)t e ->push_event e=true ->active_operands s) ->
(forall e,event_step(dec_clock s)t e ->immediate_event e=true ->active_operands s /\Qz5f.guest_arenas s) ->
(forall e,event_step(dec_clock s)t e ->needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
gas_potential s n ->exists m,gas_potential t m /\m<n) ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->exists m,gas_potential t m /\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(Qz10.source_work_total statement_steps frame_iteration (dec_clock s)) as (j & W).
assert(Cleanup:cleanup_step(dec_clock s)t j ->exists m,gas_potential t m /\m<n).
{ intro Step;apply(Other (frame_cleanup j) Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(runnable_or_cleanup (dec_clock s)t j Run W) as [Clean|Live];[exact(Cleanup Clean)|].
destruct(detailed_frame_row (dec_clock s)t j (proj1 M) Run W) as [Clean|[(b & z & Ret)|(b & z & h & Failed & Path)]];[exact(Cleanup Clean)| |].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(paid_returned_event s t b w z n M Geo Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia].
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Ret Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(push_returned_event s t b w z n M Geo Layout Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia]. }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Ret Imm) as (Lay & Ar).
destruct(immediate_returned_event s t b z n M Geo Lay Ar (immediate_byte_range b Imm) Pot Ret) as (m & P & B);exists m;split;[exact P|unfold push_byte_price in B;destruct(_=?_) in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91)) as [Known|No].
* apply(basic_event_debit s t b z n (proj1 M) Known (basic_geometry_active s Live (fun ev rec tail Ch=>placed_basic _ _ _ (Geo ev rec tail Ch))) Pot Ret).
* apply(Other (opcode_returned b z) Ret);[split;[exact Quoted|split;[exact(returned_byte_valid (dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(caught_paid_debit s t b w n M Em Geo Live Q Quoted Pot Path).
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Failed Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(caught_push_debit s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Failed Imm) as (Lay & Ar).
exact(caught_immediate_debit s t b n M Em Geo Lay Live Ar (immediate_byte_range b Imm) Pot Path). }
destruct(raises_directly b) eqn:B.
* assert(G:frame_chain_layout(state_frame s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(same_memory_chain (state_frame s) s _ _ _ eq_refl Ch)). }
exact(invalid_opcode_pays (dec_clock s)t b n (proj1 M) (exception_geometry_active (state_frame s) Live (placed_exception (state_frame s) M Em G)) (potential_memory s (dec_clock s) n eq_refl eq_refl Pot) B Path).
* exact(Other (opcode_failed b z h) Failed (conj Quoted B) Push Imm Pot).
Qed.
End Qz13d0.

Module Qz13d1.
Import Qz704.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz60f Qz62f Qz94a Qz850 Qz70c Qz251 Qz71c Qz84d Qz2cd Qz2d3 Qz2c1 Qz1c6 Qz1c5 Qz2e3 Qz2e4 Qz5f Qz13d0 Qz2f0 Qz70d Qz17 Qz22 Qz437 Qz7e Qz19d Qz1a3 Qz5 Qz3 Qz1 Qz703 Qz50 Qz2c4 Qzf43 Qzf Qz2b2 Qzedb Qz2a3 Qz2ff Qz84e Qz2e0 Qz2f3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz869 Qz865 Qz714.
Import Qz13ce Qz13be Qz13cf Qz1219 Qz13a3 Qzd8a Qzef9 Qzdb Qz96b.
Definition executing_allocated_head {F}(s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\spill_chain s ev rec ((ev,rec)::tail) /\nested_frames root stack ((ev,rec)::tail).
Theorem executing_allocated_checks {F}(s:state 64 F)d ev rec tail:
executing_allocated_head s ->frame_inputs s d ev rec tail ->
located_frame_check ev rec tail=true /\forall hp fp scratch,arena_pointers s hp fp scratch ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true.
Proof.
intros (child & cur & rest & root & stack & ((E & R & Empty & Placed) & Bank & Record) & Chain & Nest) (Active & Cur & Read).
unfold active_child in E;unfold active_pointer in Active,Cur;rewrite E in Active;injection Active as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s _ _ _ Chain _ (read_frames_sound d s _ _ _ Read))as Eq;injection Eq as <-.
split;[apply located_frame_exact;exact(proj1(nested_frame_geometry _ _ _ Nest))|].
intros hp fp scratch (_ & _ & S).
destruct Bank as(base & cap & top & B & C & T & Order & Side).
destruct Placed as(b & h & c & f & sp & B' & H & C' & Size & Limit & Low & Gap & Rest).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite S in T;injection T as <-.
destruct(active_bank_from_fields s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)
as(P & Check & _);exact(conj P Check).
Qed.
End Qz13d1.

Module Qz13d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Definition observed_equal {F}(s t:state 64 F)ev rec:=forall a,observed_link ev rec a ->memory t a=memory s a.
Lemma caught_observed {F}(s t:state 64 F)ev rec err rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->observed_equal s t ev rec.
Proof.
intros M Fr Gap (Ev & R & Empty & _) Err Run a (Watch & Done).
destruct(exception_frame_keys s t ev rec err rv [] eq_refl M Empty Ev R Fr Gap Err Run)as(_ & Keep).
apply Keep;split;[|exact Done]. intros i I;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)| |].
- destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.

Lemma checked_frame_observed {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct Live as(Stack & Bank & Record);split.
- exact(executing_stack_phrase leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a (Observe & _);exact(stack_phrase_cells leaf en z ev rec fuel r Check M Fr Gap (conj Stack(conj Bank Record)) Run Flow a Observe). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Before a Watch)).
Qed.

Definition allocated_launch_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack ((ev,rec)::tail) /\
spill_chain s ev rec ((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qz13d2.

Module Qz13d3.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13be Qz1100 Qz463 Qzf Qzf43 Qz703.
Import Qz13bf Qz13ce Qz13d2 Qzedb Qz1219 Qzef9 Qz2b2 Qz13a3 Qz44e Qz2cd.

Definition root_operand_placement {F}(s:state 64 F):=forall ev rec,
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\bank_excludes_record s ev rec.

Lemma allocated_root_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->
root_operand_placement head ->allocated_launch_head start(initial_frames head).
Proof.
intros D start U P At Time Root Place;pose proof(executing_record_seed input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev & rec & E & C & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr & Floor & Gap).
destruct(Place ev rec E C)as(Stack & Bank).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call driver head (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.




Definition allocated_driver_prefixes {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
forall head x,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->allocated_launch_head start x.




Lemma allocated_prefix_records {F}(start:state 64 F):allocated_driver_prefixes start ->
forall lower,unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
executing_record_steps start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At (prefix_next head x y Past On Step) Active Time)
as(ev & rec & tail & root & stack & (_ & _ & Record) & _);exact Record.
Qed.
End Qz13d3.

Module Qz13d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Definition suspended_stack_state {F}(s:state 64 F) child rec parent:=
startup_stack s child rec /\bank_excludes_record s child rec /\holds(suspended_output parent rec)(memory s).
Lemma stack_state_data {F}(s t:state 64 F) child rec parent:
memory_globals t=memory_globals s ->suspended_stack_state s child rec parent ->suspended_stack_state t child rec parent.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma suspended_exception {F}(s t:state 64 F)child rec parent err rv:
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->suspended_stack_state t child rec parent.
Proof.
intros M Fc Fp Gap Above ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(suspended_output_frame s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem suspended_stack_frame_call {F}(s t:state 64 F)child rec parent op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z child rec parent).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(suspended_phrase_flow leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t child rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End Qz13d4.

Module Qz13d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13d4 Qz13c4 Qz1218 Qzef9 Qz1219.
Lemma suspended_stack_high_data {F}(s t:state 64 F)ev rec parent:
frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
suspended_stack_state s ev rec parent ->suspended_stack_state t ev rec parent.
Proof.
intros (Lo & Roof & _) (_ & RoofP & _) Gap Above Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr [(i & I & ->)|(i & I & ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_immediate_suffix {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:suspended_stack_state u ev rec parent).
{ apply(suspended_stack_high_data s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
destruct Lu as(Stack & Bank & Packet);apply(stack_state_data z t ev rec parent (eq_trans End Last)).
apply(suspended_phrase_flow immediate_push_end u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good ||exact Logic.I.
Qed.
End Qz13d5.

Module Qz13d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13d4 Qz13c4 Qz1218 Qzef9 Qz1219.
Import Qz13ce Qz13cb Qz13be Qz843.
Lemma executing_stack_high_data {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qz13d2 Qz13cc Qz13cd.
Theorem executing_immediate_suffix {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(stack_phrase_cells immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack & Bank & Packet);split.
- apply(executing_stack_data z t ev rec (eq_trans End Last)).
exact(executing_stack_phrase immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr (Watch & _);rewrite(f_equal fst (eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n heap_limit)with scratchStart in Fit.
destruct Watch as[(off & Small & ->)|HiAddr];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Import Qz7 Qz126 Qz710 Qz711 Qz71a.
Import Qz2f5 Qzef9 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250 Qz1c2.
Lemma executing_immediate_body {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Good).
+ intros addr (W & _);exact(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Good addr W).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
destruct(executing_immediate_suffix u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem executing_immediate_dispatch {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(executing_immediate_body en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(executing_stack_data u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem executing_placed_byte_frame {F}(s t:state 64 F)ev rec hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(executing_stack_frame_call s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(checked_frame_observed s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(executing_immediate_dispatch b en z ev rec hp r (conj A B) eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ apply(executing_stack_data u t ev rec (f_equal (@memory_globals _)End));exact(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ intros addr Watch;rewrite(f_equal (@memory 64 F)End:memory t=memory u);exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma executing_stack_floor {F}(s:state 64 F) ev rec:
executing_stack_state s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-;lia.
Qed.
End Qz13d6.

Module Qz13d7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz994 Qz1a2.
Import Qz9b7 Qz191.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz65a Qz5f7.
Local Abbreviation storage_get := (function_body guestFn_get_pre_tx_storage).
Definition after_storage_mark := match storage_get with DecCall _ _ _ _ (Seq _ (Seq _ q)) => q | _ => Skip end.
Lemma storage_lookup_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(function_body guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;set (p:=function_body guestFn_stor_lookup) in *.
refine(checked_normal_frame_control p s (fun st=>st=state_frame s) C (fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get")) _ ltac:(intros q H;discriminate H) p eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L (function_body guestFn_htab_get).
rewrite(get_return_frame entry finish r (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Theorem storage_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start storage_get s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(storage_get,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call after_storage_mark),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_storage_mark,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_storage_mark) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz7e.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qz13d7.

Module Qz13d8.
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
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz654 Qz4c1 Qz13d7.
Definition storage_reader_names:=Eval vm_compute in grow_preparation 18 [strlit "ws_get_storage"].
Definition storage_reader f:=negb(bool_decide(f=strlit "htab_set")) && existsb(fun k=>bool_decide(f=k))storage_reader_names.
Definition cache_free_body:=excludes_site setter_header storage_reader.
Definition cache_body:=function_body guestFn_ws_storage_trie.
Definition cache_call_check(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||excluded_entry setter_header storage_reader d.
Example closed_cache_call_check:forallb cache_call_check(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP guest_table(strlit "ws_storage_trie")=Some([(strlit "root",One)],(cache_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cache_table_entry fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb cache_call_check fs=true ->
f<>strlit "ws_storage_trie" ->storage_reader f=true ->cache_free_body b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold cache_call_check,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma enter_cache_or_safe {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz7e.entry_call s f args b ls rt ->storage_reader f=true ->cache_free_body b=true \/b=cache_body.
Proof.
intros C (vs & _ & L & _) A;destruct(decide(f=strlit "ws_storage_trie")) as [->|N];[right;exact(mapped_body _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cache_table_entry _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma cache_path_step {F} p (s:state 64 F) q u:code s=guest_table ->child_run p s q u ->cache_free_body p=true ->cache_free_body q=true \/q=cache_body.
Proof.
intros C Step;destruct Step;unfold cache_free_body;cbn [excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem storage_cache_dominates_setter {F}(start s:state 64 F):code start=guest_table ->
reached after_storage_mark start (function_body guestFn_htab_set) s ->exists en,reached after_storage_mark start cache_body en /\reached cache_body en (function_body guestFn_htab_set) s.
Proof.
intros C R;assert(All:forall p u,reached after_storage_mark start p u ->cache_free_body p=true \/exists en,reached after_storage_mark start cache_body en /\reached cache_body en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as [Safe|(en & At & Within)].
- destruct(cache_path_step _ _ _ _ (path_code _ _ C _ _ Site) H Safe) as [S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R) as [Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qz13d8.

Module Qz13d9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition merge_helper f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition after_outer:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End Qz13d9.

Module Qz13da.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition remove_last:=Op Sub [loc "n";Const(n2w 1)].
Definition remove_slot i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition shuffle_last:=If(Cmp NotEqual(loc "i")remove_last)
(copy_call(remove_slot(loc "i"))(remove_slot remove_last)(loc "esz")) Skip.
Definition shorten_list:=Store(Op Add[loc "l";Const(n2w 8)])remove_last.
Definition remove_match:=Seq shuffle_last(Seq shorten_list(panLang.Return(Const(n2w 0)))).
Lemma shuffle_last_frame {F}(s t:state 64 F) data i n width:
code s=guest_table ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(shuffle_last,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold shuffle_last in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")remove_last))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as <-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(remove_slot(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold remove_slot;cbn [eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply frame_slot_offset;nia).
destruct(copy_call_range s t (remove_slot(loc "i")) (remove_slot remove_last) (loc "esz") _ width C D W Small ltac:(rewrite Addr;nia) E)as(L & Writes).
split;[exact L|intros a [Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem remove_match_frame {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & _ & Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Qz13da.

Module Qz13db.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Definition row_matches:=Cmp Equal(panLang.Load One(remove_slot(loc "i")))(loc "idx").
Definition remove_step:=Seq(If row_matches remove_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma remove_match_exit {F}(s t:state 64 F) r:evaluate(remove_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold remove_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shuffle_last,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound shuffle_last eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shorten_list,u))as[[z|]v]eqn:B.
+ intros [= <- <-];pose proof(falls_through_sound shorten_list eq_refl _ _ _ B)as E;destruct z;simpl in *;auto.
+ rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma remove_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(remove_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(remove_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold remove_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(remove_match,s))as[[res|]u]eqn:R in E;[|contradiction(remove_match_exit _ _ _ R)].
injection E as <- <-;pose proof(remove_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem remove_loop_frame {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(remove_match_frame (dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import Qzdb Qz7f Qz29f Qz29e Qz384.
Lemma returning_list_field {F}(s:state 64 F)l off value v:
has_word s(strlit "l")l ->gas_cell s l off=panSem.Word value ->
eval s(header_load(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(scalar_load_word _ _ _ E)as(w & ->).
destruct(local_field_pointer s _ _ w E)as(p & P & Cell);unfold has_word in P;rewrite L in P;injection P as <-;congruence.
Qed.
Theorem builder_remove_list_frame {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(remove_loop_frame l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Qz13db.

Module Qz13dc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz1b.
Theorem growing_builder_list {F}(s t:state 64 F) l hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(seq_done _ _ _ _ Tail)as(u & Copy & Stores);destruct(seq_done _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w width) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (width*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Qz13dc.

Module Qz13dd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Theorem full_builder_slot {F}(s t:state 64 F) l hp count width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_builder_list entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End Qz13dd.

Module Qz13de.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition builder_list_layout {F}(s:state 64 F) l data (hp:word 64) count cap width frame:=
vector_words s l data count cap /\count<=cap /\0<cap /\0<width /\w2n data+cap*width<=w2n heap_limit /\
forall a,cells frame a ->w2n a+8<=w2n hp /\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem pushed_builder_slot {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\
forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & New & Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[unfold outside_bytes in *;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_builder_slot s t l hp count width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & _ & _ & _ & Room & Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End Qz13de.

Module Qz13df.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Definition upsert_hit:=panLang.Return(remove_slot(loc "i")).
Definition upsert_step:=Seq(If row_matches upsert_hit Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition upsert_search:=While remove_guard upsert_step.
Lemma upsert_step_cases {F}(s t:state 64 F)data i width r:has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "esz")(n2w width) ->evaluate(upsert_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold upsert_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[test]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- unfold upsert_hit in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body remove_slot loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as <- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem upsert_found_slot {F}data n width i(s t:state 64 F)rv:
i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(upsert_search,s)=(Some(panSem.Return rv),t) ->
exists j,j<n /\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Le P Id Nn W E.
unfold upsert_search in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(upsert_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(upsert_step_cases (dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as <- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz13df.

Module Qz13e0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Definition upsert_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma append_indexed_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_slot entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr & -> & End & Keep).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away & Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_ & _ & _ & Pos & _);unfold outside_bytes in Away;lia.
Qed.
End Qz13e0.

Module Qz13e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e0 Qz885.
Theorem builder_upsert_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_ & Away & _);split;[unfold outside_bytes in *;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(append_indexed_slot q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq Aq Final)as(ptr & V & End & Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway & E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Qz13e1.

Module Qz13e2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz7bb.
Definition index_tag:=scalar_writer(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition index_part src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition index_key_piece p:=p=index_tag \/p=index_part(strlit "addr")8 20 \/p=index_part(strlit "key")28 32.
Lemma builder_key_piece_frame {F}(s t:state 64 F) buf p:
index_key_piece p ->code s=guest_table ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(index_part src off len,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply frame_slot_offset;lia).
destruct(Qz15f.copy_call_range s t _ (Var Local src) (Const(n2w len)) _ len C (increment_eval s _ _ (n2w off) K) eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite A;lia) E)as(L & W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia) ltac:(lia) Run)|apply(Part _ 28 32 ltac:(lia) ltac:(lia) Run)].
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F s t (loc "kb") _ buf C K ltac:(lia) Run)as(L & W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Qz13e2.

Module Qz13e3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Definition index_record_dst off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off) end.
Lemma index_record_address {F}(s:state 64 F) rec off:
has_word s(strlit "rec")rec ->eval s(index_record_dst off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply increment_eval;exact R]. Qed.
Lemma index_record_store {F}(s t:state 64 F) rec width off value a:
mapped s ->has_word s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(index_record_dst off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(store_above s t _ _ _ (w2n rec) M (index_record_address s rec off R));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma index_record_copy {F}(s t:state 64 F)rec src a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply frame_slot_offset;lia).
destruct(Qz15f.copy_call_range s t _ src (Const(n2w 32)) _ 32 C (increment_eval s _ _ (n2w 48) R) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite A;lia) E)as(_ & W).
apply W;left;rewrite A;lia.
Qed.
Definition zero_index_record:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma index_record_zero {F}(s t:state 64 F)rec a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(zero_index_record,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(memzero_separate_range entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity) Fit (or_introl Old))as Sep.
exact(run_memory_cell (function_body guestFn_memzero) entry a C Sep (_,entry) (reached_root _ _) eq_refl _ _ Run).
Qed.
End Qz13e3.

Module Qz13e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition index_norm p:=forall(s t:state 64 F),reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma index_norm_store off value:off<width ->index_norm(Store(index_record_dst off)value).
Proof. intros Off s t At K R E;exact(index_record_store s t rec width off value a (path_mapped _ _ _ _ M At) R Off Fit Old E). Qed.
Lemma index_norm_copy src:80<=width ->index_norm(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(index_record_copy s t rec src a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_zero:80<=width ->index_norm zero_index_record.
Proof. intros Size s t At K R E;exact(index_record_zero s t rec a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_set args:index_norm(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(returning_local_call s t None _ _ E)as(b & ls & rt & val & u & Entry & Run & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & A & Look & Tick);rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma index_norm_seq p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_norm q ->index_norm(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(seq_done _ _ _ _ E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_norm_if g p:index_norm p ->index_norm(If g p Skip).
Proof.
intros P s t At K R E;destruct(normal_branch_reach _ _ _ _ _ _ _ At E)as[(Sub & A)|(_ & SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as <-].
Qed.
Definition index_ret p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma index_ret_seq p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_ret q ->index_ret(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(returning_sequence _ _ _ _ _ Fall E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_return e:index_ret(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition allocated_index_fields (p:prog 64):=match p with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))))))=>q
|Dec _ _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition index_fields (storage:bool):=allocated_index_fields(function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition index_width(storage:bool):N:=if storage then 32 else 80.
End Qz13e4.

Module Qz13e5.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Import Qz10c0 Qzcd1 Qz40a Qz39b Qz1a3 Qz2a0 Qz70 Qz46 Qz4d.
Local Opaque guestAst guest_table message_wrapper.
Import Qz10db Qz4d1 Qz51 Qz8c Qz3c Qz172.
Import Qz10dc Qz2f5 Qz4b8 Qz630 Qz5da Qz17.


Definition builder_key:=strlit "bal_key_buf".
Definition after_builder_name:=fun f=>outside_block_callers f &&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qz2f5.entry_ok builder_key after_builder_name)(functions guestAst)=true /\
keeps_key builder_key after_builder_name (Seq Skip first_system_site)=true /\
output_tail_floor_check(Seq Skip first_system_site)=true /\
keeps_key builder_key after_builder_name message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzcd8 Qz684 Qz1a3 Qz63b Qz49 Qz4b8 Qz630.




Import Qz9b4 Qz1a2.
End Qz13e5.

Module Qz13e6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition index_record_alloc storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Definition pending_index p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qz13e6.

Module Qz13e7.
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
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz4c1 Qz13d7.
Import Qz13d8 Qz65c Qz13d9 Qz320 Qz46c Qz654 Qz1 Qz1a3 Qz431.
Import extra.
Import Qz13e6 Qz5f7 Qz2c8.
Definition builder_index_name(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition builder_fill_names:=Eval vm_compute in grow_preparation 18 [strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition builder_fill_member f:=existsb(fun k=>bool_decide(f=k))builder_fill_names.
Definition builder_operand storage (args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=builder_index_name storage)|_=>false end.
Definition other_builder_operand storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(builder_operand storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(excluded_entry(other_builder_operand storage)builder_fill_member)(functions guestAst)=true /\
excludes_site(other_builder_operand storage)builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_fill_setter_source {F}storage (s en:state 64 F):
code s=guest_table ->reached(index_record_alloc storage)s (function_body guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(builder_index_name storage)=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parent).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent (index_record_alloc storage) s en (function_body guestFn_htab_set)
C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Look & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe & Root).
pose proof(excluded_reach _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:builder_operand storage args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_builder_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & value & -> & T & K & V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[builder_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E.
Qed.
End Qz13e7.

Module Qz13e8.
Import Qz334.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3.
Import Qzec7 Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1 Qz183.
Import Qz2e4 Qz2d9 Qze5 Qzd8c Qz2da Qz4ab Qz2b2 Qz1c1 Qzde9 Qz2f5 Qzd8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qzed8 Qz13e7.
Definition catalog_opcode_keys:=table_global_keys++[strlit "bal_accounts";builder_index_name false].
Definition catalog_leaf_keys:=handler_global_keys++catalog_opcode_keys.




Local Opaque dispatcher evaluate guest_table.


Lemma exception_catalog_footprint {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qz13e8.

Module Qz13e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_push_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_pop_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame s t ev sp rv Ev Sp Run)as(_ & _ & Words).
intros a Low;apply Words;exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
- pose proof(pop_exception_memory s t tag exn (proj1 M) Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_slot_older_words {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i mark_safe_slots ->a<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
pose proof(frame_slots_separate p en ev _ _ a (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en a (proj1 M) Safe (p,en)(reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run).
Qed.
Definition stack_catalog_observation {F}(origin:state 64 F)ev rec (s:state 64 F):=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma stack_call_catalog_observation {F} root (start origin:state 64 F) ev rec:
mapped start ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start (stack_catalog_observation origin ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Kx & Wx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Khandler:forall k,List.In k handler_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold active_child;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }

split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite <-(Wx a Small).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(catalog_slot_older_words x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(catalog_pop_older_words(set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(catalog_push_older_words(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.

Theorem stack_phrase_catalog_footprint {F} stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B (St & K & W);split;[exact(startup_stack_data x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
exact(stack_call_catalog_observation stmt s s ev rec M Fr).
Qed.
End Qz13e9.

Module Qz13ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159 Qz152 Qz2e4.
Import Qzf26 Qzf23.
Import Qzef9.
Import Qz13e8 Qz13e9.
(* The successful swap writes only within the operand array present at entry. *)
Theorem swap_positions_memory {F}(s t:state 64 F) ev i j sp base (cap:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 8=panSem.Word base ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall a,outside_interval(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->
w2n base<=w2n(swap_pointer base sp k) /\w2n(swap_pointer base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA & HiA);destruct(Band j Lj)as(LoB & HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(bounded_store_effect _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VB in H;injection H as <-;lia) WriteA)as(Gu & Ku).
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(bounded_store_effect _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VA in H;injection H as <-;lia) WriteB)as(Gz & Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold outside_interval in *;lia..].
Qed.
End Qz13ea.

Module Qz13eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qzf07 Qzf06 Qzef9.
Import Qz13e8.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis stack:forall s,P s ->startup_stack s ev rec.
Hypothesis phrase:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma swap_call_invariant (s t:state 64 F) item sp r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u (set_locals (locals s) u) eq_refl);exact(positions en u (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (data s en eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_invariant (s t:state 64 F) item r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
P s ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_invariant b (s t:state 64 F) r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf07.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_invariant en u _ result M Fr A (data s en eq_refl Live) Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End Qz13eb.

Module Qz13ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Lemma swap_positions_executing {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Run.
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct Bank as(base & cap & top' & B' & C' & T & Le & Side).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Top in T;injection T as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a [(off & Bound & ->)|Hi];apply Keep;unfold outside_interval.
- rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a (W & _);exact(Watch a W)].
split.
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child & r & A & Cur & _ & Low & _ & Valid);unfold active_child in *;rewrite Ev in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
exists ev,rec;unfold active_child;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Cell by lia.
Qed.

Theorem swap_dispatch_executing {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\observed_equal s x ev rec).
refine(swap_dispatch_invariant ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x (S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx (S & Words) E Good.
destruct S as(St & Bk & R);split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.

Import Qzf2b.
Theorem executing_swap_byte_frame {F}(s t:state 64 F) ev rec hp b:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(executing_placed_byte_frame s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(swap_dispatch_executing b en z ev rec r (conj Lo Up) eq_refl M Fr Gap Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
End Qz13ec.

Module Qz13ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz11f8 Qz11fe.
Lemma indexed_swap_positions_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(indexed_stack_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(stack_swap_indexed_return en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
End Qz13ed.

Module Qz13ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Definition swap_limit (key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition extended_swap_guard key:=Cmp Lower (gas_load(strlit "ev")16)(swap_limit key).
Definition positioned_swap_call (a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition extended_swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition guarded_swap_suffix key a b:prog 64:=Seq(If(extended_swap_guard key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(positioned_swap_call a b)extended_swap_end).
Theorem indexed_guarded_swap {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(indexed_stack_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(indexed_stack_phrase_flow extended_swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qz13ee.

Module Qz13ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Definition decoded_slot:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma decoded_slot_bound {F}(s:state 64 F)w:has_word s(strlit "x")w ->
exists n,eval s decoded_slot=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[decoded_slot eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma decode_single_returns_byte {F}(s t:state 64 F)w v:has_word s(strlit "x")w ->
evaluate(function_body guestFn_decode_single,s)=(Some(panSem.Return v),t) ->
exists n,v=ValWord n /\w2n n<256.
Proof.
intros X Run;destruct(decoded_slot_bound s w X)as(n & Decoded & Bound).
cbn[function_body guestFn_decode_single body]in Run;fold decoded_slot in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as <- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_ && _)%bool in Run|];discriminate.
Qed.
End Qz13ef.

Module Qz13f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Definition swapn_suffix:=guarded_swap_suffix(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition swapn_decode:=DecCall(strlit "n") One (strlit "decode_single")[Var Local(strlit "imm")]swapn_suffix.
Theorem swapn_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qz13f0.

Module Qz13f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz13f0 Qz196.
Definition swapn_read:=DecCall(strlit "imm") One (strlit "code_imm")[]swapn_decode.
Theorem swapn_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(swapn_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_swapn_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz13f1.

Module Qz13f2.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qze6 Qz6bd Qz46.
Open Scope N_scope.

Definition byte_return_expr (e:exp 64) :=
match e with panLang.LoadByte _ => true | panLang.Const w => w2n w <? 256 | _ => false end.
Lemma code_immediate_byte {F}(s t:state 64 F)v:
evaluate(function_body guestFn_code_imm,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<256.
Proof.
apply (@all_returns_sound F byte_return_expr (fun v=>exists w,v=ValWord w /\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[byte_return_expr]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as <-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply loaded_value_small;exact Read.
Qed.

Definition exchange_positions (imm:word 64):word 64 * word 64 :=
let k:=word_xor imm (n2w 143) in
let q:=word_lsr k 4 in let r:=word_and k(n2w 15) in
if w2n q <? w2n r then ((q+n2w 1)%w,(r+n2w 1)%w)
else ((r+n2w 1)%w,(n2w 29-q)%w).
Definition exchange_position_check i :=
let '(a,b):=exchange_positions(n2w(N.of_nat i)) in
(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb exchange_position_check (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exchange_positions_bounded (imm:word 64):
w2n imm<256 ->let '(a,b):=exchange_positions imm in w2n a<=16 /\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with (x:=N.to_nat(w2n imm)) in All.
- unfold exchange_position_check in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(exchange_positions imm);apply andb_true_iff in All as(A & B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End Qz13f2.

Module Qz13f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz192.
Definition exchange_suffix:=guarded_swap_suffix(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition exchange_max:=DecCall(strlit "mx") One (strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]exchange_suffix.
Theorem exchange_max_indexed {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qz13f3.

Module Qz13f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz192.
Import Qz13f2 Qz13f3.
Definition exlocal (k:mlstring):exp 64:=Var Local k.
Definition exinc (k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition exchange_assign (a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition exchange_branch:prog 64:=
If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r")))
(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")))
(exchange_assign(exinc(strlit "r"))exsub).
Lemma assigned_pair {F}(s t:state 64 F)a b i j:
eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s |+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->
evaluate(exchange_assign a b,s)=(None,t) ->
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros A B Run;unfold exchange_assign in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as <-;repeat split;reflexivity.
Qed.
Lemma exinc_value {F}(s:state 64 F)k v:has_word s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma exchange_branch_positions {F}(s t:state 64 F)q r:
has_word s(strlit "q")q ->has_word s(strlit "r")r ->evaluate(exchange_branch,s)=(None,t) ->
let '(i,j):=if w2n q<?w2n r then ((q+n2w 1)%w,(r+n2w 1)%w) else ((r+n2w 1)%w,(n2w 29-q)%w) in
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros Q R E;unfold exchange_branch in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ Q) _ E).
intros u Loc;apply exinc_value;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(exchange_assign(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ R) _ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End Qz13f4.

Module Qz13f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz192.
Import Qz13f2 Qz13f3.
Import Qz13f4.
Definition exchange_selected:=Seq exchange_branch exchange_max.
Theorem exchange_selected_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow exchange_branch s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_indexed x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (indexed_stack_transfer s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live) Run Flow).
Qed.
End Qz13f5.

Module Qz13f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz192.
Import Qz13f2 Qz13f3.
Import Qz13f4.
Import Qz13f5.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition exchange_locals:prog 64:=Dec(strlit "k") One exk(Dec(strlit "q") One exq(Dec(strlit "r") One exr(Dec(strlit "n") One (panLang.Const(n2w 0))(Dec(strlit "m") One (panLang.Const(n2w 0))exchange_selected)))).
Lemma ex_word_declaration {F}(s t:state 64 F)key e p w r:
eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->
exists u,evaluate(p,set_var key (ValWord w)s)=(r,u) /\state_frame t=state_frame u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key (ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s |+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as <- <-;exists u;auto.
Qed.
Theorem exchange_locals_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(indexed_stack_transfer t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(exchange_selected_indexed s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl (indexed_stack_transfer s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) E5 Flow).
Qed.
End Qz13f6.

Module Qz13f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qz13ed Qz11f8.
Import Qz13ee Qz13ef Qz464 Qzede.
Import Qz13f0 Qz196.
Import Qz13f2 Qz13f6.
Definition exchange_guard:prog 64:=match function_body guestFn_op_exchange with Seq _ (DecCall _ _ _ _ (Seq g _))=>g|_=>panLang.Skip end.
Definition exchange_decode:=Seq exchange_guard exchange_locals.
Lemma exchange_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(indexed_stack_phrase_flow exchange_guard s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_indexed s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition exchange_read:=DecCall(strlit "imm") One (strlit "code_imm")[]exchange_decode.
Theorem exchange_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(exchange_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_exchange_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz13f7.

Module Qz13f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Theorem immediate_suffix_catalog_footprint {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size (V & C & B & Stack) Hp Hi Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(stack_phrase_catalog_footprint immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(startup_stack_data z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n heap_limit)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qz13f8.

Module Qz13f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13f8 Qz13e9 Qz13e8 Qzef9 Qz7 Qz126 Qz710 Qz711 Qz71a.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Lemma push_charge_checked n:checked_effects(effect_function stack_effect 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma push_body_catalog {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Good)as(S & K & W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
- destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Logic.I)as(S & K & W).
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(H:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(immediate_suffix_catalog_footprint u t ev rec nbytes hp r (mapped_preserved _ _ _ _ E M) Fr A Size S H Hi Run Good)as(T & J & Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
Qed.
Theorem push_dispatch_catalog {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(push_body_catalog en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S & K & W).
split;[exact(startup_stack_data u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End Qz13f9.

Module Qz13fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qzede Qzedb Qzef9 Qz50 Qz51 Qz17 Qz1d Qz464 Qz19d Qz3 Qz5 Qze5 Qz46 Qzdb Qz2b2 Qzd8a Qz4eb Qz45f Qz45b Qzed6 Qzdff Qzed7 Qz1c2 Qz1 Qz1a2 Qz7e Qz125 Qz13ee Qz13f1 Qz13f0 Qz13f7 Qz13f3 Qz13f6 Qz13f5 Qz13f4 Qz13f2 Qz13ef Qz192 Qz509 Qz90 Qz2c9 Qz1bf Qzf05 Qzf04 Qz1ad Qz7f Qzedd Qz3c Qz152 Qz31f Qz2d1.
Import Qz196 Qz13f9 Qz2e4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F) E)). Qed.
Theorem guarded_swap_preserves (x t:state 64 F)key a b i j mx r:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(Checked extended_swap_end u t r (or_introl eq_refl) (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem swapn_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->P s ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem swapn_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(swapn_decode_preserves x last imm res Mu Fr Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.



Theorem exchange_max_preserves (s t:state 64 F)i j r:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem exchange_selected_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked exchange_branch s x _ (or_intror(or_introl eq_refl)) M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_preserves x t _ _ r (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (Same s x E Live) Run Flow).
Qed.

Theorem exchange_locals_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(exchange_selected_preserves s5 t5 imm r M Fr Small eq_refl eq_refl (Same s s5 eq_refl Live) E5 Flow).
Qed.

Lemma exchange_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked exchange_guard s x _ (or_intror(or_intror(or_introl eq_refl))) M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_preserves s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem exchange_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(exchange_decode_preserves x last imm res Mu Fr Nval Small (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.


End ExtendedSwaps.

Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma checked_swap_tail stmt s t r:In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Proof. intros [<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem op_swapn_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem op_exchange_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End ChargedExtendedSwaps.
End Qz13fa.

Module Qz13fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159 Qz152 Qz2e4.
Import Qzf26 Qzf23.
Import Qzef9.
Import Qz13e8 Qz13e9.
Definition swap_catalog_state {F}(origin s:state 64 F)ev rec:=
startup_stack s ev rec /\
(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma swap_catalog_data {F}(origin s t:state 64 F)ev rec:
memory_globals t=memory_globals s ->swap_catalog_state origin s ev rec ->swap_catalog_state origin t ev rec.
Proof.
intros E (S & K & W);split;[exact(startup_stack_data s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.


Import Qz13ea.
Lemma swap_positions_catalog_return {F}(origin s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr I J Height Li Lj ((Ev & R & Empty & St) & Keys & Words) Run.
destruct St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
destruct(swap_positions_memory s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G & Keep).
assert(Fields:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End Qz13fb.

Module Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qzf07 Qzf06 Qzef9.
Import Qz13e9 Qz13fb Qz13e8.
Lemma swap_catalog_phrase {F}(origin:state 64 F)stmt (s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros Static M Fr (St & K & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' & K' & W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import Qz13eb.




Theorem swap_dispatch_catalog {F} b (origin s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
swap_catalog_state origin t ev rec.
Proof. exact(swap_dispatch_invariant ev rec (fun x=>swap_catalog_state origin x ev rec)
(fun x y=>swap_catalog_data origin x y ev rec)(fun _ H=>proj1 H)
(fun stmt x y=>swap_catalog_phrase origin stmt x y ev rec)
(fun x y=>swap_positions_catalog_return origin x y ev rec) b s t r). Qed.
End Qz13fc.

Module Qz13fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzef9 Qz13e8.
Import Qz13fb Qz13fc Qzf07.
Definition catalog_interval {F}(origin s:state 64 F)ev rec lo:=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma catalog_interval_data {F}(origin s t:state 64 F)ev rec lo:
memory_globals t=memory_globals s ->catalog_interval origin s ev rec lo ->catalog_interval origin t ev rec lo.
Proof.
intros D (St & K & W);split;[exact(startup_stack_data s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem dispatch_frame_interval {F}(s t:state 64 F)ev rec op lo:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
catalog_interval s z ev rec lo) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem dispatch_frame_from_catalog {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
swap_catalog_state s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(dispatch_frame_interval s t ev rec op 0 Fetch M Fr Low Gap St
(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a))) Run)
as(Seen & Keys & W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.

Theorem swap_byte_catalog {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (n2w b) Fetch M Fr Low Gap St).
intros z r Run Good;exact(swap_dispatch_catalog b s (dispatch_entry s(n2w b)) z ev rec r Range
eq_refl M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
Qed.
End Qz13fd.

Module Qz13fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Lemma catalog_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
swap_catalog_state origin t ev rec.
Proof.
intros Fr A Width ((V & C & B & Stack) & Keys & Words) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import Qzf2e Qz464.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>swap_catalog_state origin x ev rec).
Lemma checked_catalog_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(swap_catalog_data origin x y ev rec E)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(swap_catalog_phrase origin q x t ev rec fuel r Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (stack_call_catalog_observation root start origin ev rec M Fr) M fuel site f args Write Here).
Qed.
End Regions.
Theorem jump_body_catalog {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->swap_catalog_state origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->swap_catalog_state origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(checked_catalog_regions _ s origin ev rec jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(catalog_pc_store origin x y ev rec _ _ res Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz13fe.

Module Qz13ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import extra.
Import Qz17 Qz1d Qz45b Qz51.
Import Qz13fe Qzf30 Qz13fb Qz13fd Qzef9 Qz13e8 Qz126.
Lemma nullary_catalog_dispatch {F}(s t:state 64 F)op f p (P:state 64 F->Prop) r:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros(cost & Route) Look Op M Move Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.

Local Transparent dispatcher guest_table.
Definition jump_byte (conditional:bool):N:=if conditional then 87 else 86.
Definition jump_name (conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma jump_route_entry conditional:
(exists cost,dispatch_route (n2w(jump_byte conditional)) dispatcher=Some(cost,Some(nullary_leaf(jump_name conditional)))) /\
lookup_code guest_table (jump_name conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem jump_frame_catalog {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(jump_byte conditional)))in *.
destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(jump_body_catalog conditional s (set_locals FEMPTY(dec_clock en)) t' ev rec out
M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz13ff.
