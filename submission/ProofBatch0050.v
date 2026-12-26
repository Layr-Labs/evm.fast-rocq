From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0047 ProofBatch0005 ProofBatch0004 ProofBatch0014 ProofBatch0049 ProofBatch0034 ProofBatch0009 ProofBatch0001 ProofBatch0040 ProofBatch0038 ProofBatch0045 ProofBatch0032 ProofBatch0013 ProofBatch0033 ProofBatch0044 ProofBatch0041 ProofBatch0031 ProofBatch0018 ProofBatch0016 ProofBatch0039 ProofBatch0029 ProofBatch0019 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0012 ProofBatch0010 ProofBatch0028 ProofBatch0023 ProofBatch0035 ProofBatch0043 ProofBatch0042 ProofBatch0037 ProofBatch0025 ProofBatch0021 ProofBatch0046 ProofBatch0036 ProofBatch0048.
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
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Stdlib Require Logic.FunctionalExtensionality.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzb80.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz936 Qzb6d Qz452 Qz41a Qz1a0 Qz428 Qz8e9 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal Qz1d1 Qz3f0.
Theorem finish_indexed_pool {F}(s t:state 64 F) h hp live kinds fr node:
mapped s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds.
Proof.
intros M (out & dst & sec & Hp & Out & Dst & Room & WS & DS & High & Sec & Blocks & Graph & Paths & Above)
(Val & Cache & Edges) Al Cap In Layout Top Nd Data Run.
assert(Low:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in WS;pose proof(N.le_max_l (w2n sponge_frontier)(w2n out+40));lia).
assert(Nodes:forall n, live n -> w2n sponge_frontier<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(walk_heap_monotone fill_finish_call s t hp None ltac:(vm_compute;reflexivity) M Hp Cap Run Logic.I)as(next & Next & Growth).
destruct(finish_indexed_paths s t h hp next live kinds fr node M Hp Al (proj1 Growth) Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P & A).
destruct(finish_indexed_structure s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G & E).
destruct(finish_indexed_value_cache s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V & C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite <-Sec;apply(finish_borrowed_word s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n & I & B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound _ 12) fill_finish_call ltac:(vm_compute;reflexivity) s t None (proj1 M) Run);exact Out.
- split.
+ rewrite(full_globals_sound (strlit "mpt_key_scratch") _ (preserves_key_sound _ 12) fill_finish_call ltac:(vm_compute;reflexivity) s t None (proj1 M) Run);exact Dst.
+ assert(B:trie_blocks(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End Qzb80.

Module Qzb81.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Definition waiting_indexed_frame {F}(s:state 64 F)fr hp live kinds:=
w2n heap_limit<=w2n fr /\w2n fr+48<=dimword 64 /\exists n i,live n /\i<=16 /\
memory s(fr+n2w 8)%w=Word n /\memory s(fr+n2w 16)%w=Word(n2w i) /\
(kinds n=extension_block \/kinds n=branch_block) /\indexed_frame_data s fr n hp live kinds.
Lemma frame_waiting_indexed {F}(s t:state 64 F) fr hp next live kinds:
waiting_indexed_frame s fr hp live kinds ->
(forall off,off=8 \/off=16 \/off=40 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w) ->
(suspended_compact s fr hp live kinds ->suspended_compact t fr next live kinds) ->
waiting_indexed_frame t fr next live kinds.
Proof.
intros(Low & Room & n & i & In & Bound & Nd & Idx & K & Data) W Compact.
split;[exact Low|split;[exact Room|exists n,i]].
rewrite W by auto;rewrite(W 16)by auto;repeat first[assumption|split].
unfold indexed_frame_data in *;destruct K as[Ext|Br];[rewrite Ext in *;auto|rewrite Br in *;rewrite W by auto;assumption].
Qed.
Theorem finish_waiting_frames {F}(s t:state 64 F)(frames:list word64)h hp next live kinds n q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")n ->split_path_pool s h hp live kinds ->
live n ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q n ->
evaluate(fill_finish_call,s)=(None,t) ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
forall fr,List.In fr frames ->waiting_indexed_frame t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(frame_waiting_indexed s t fr hp next live kinds Old).
- intros off O;apply(indexed_finish_scratch s t h hp live kinds n q M Top Nd Pool In Cap Lay Data Run).
rewrite frame_slot_offset by lia;lia.
- intros Susp;exact(finish_suspended_compact s t h hp next live kinds n q fr M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run).
Qed.
End Qzb81.

Module Qzb82.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb76 Qzb81 Qz8e9 Qz3f0.
Definition active_indexed_frame {F}(s:state 64 F)fr hp live kinds:=
w2n heap_limit<=w2n fr /\w2n fr+48<=dimword 64 /\exists n i,live n /\i<=16 /\
memory s(fr+n2w 8)%w=Word n /\memory s(fr+n2w 16)%w=Word(n2w i) /\indexed_frame_data s fr n hp live kinds.
Definition indexed_walk_frames {F}(s:state 64 F)frames hp live kinds:=
match frames with nil=>True|fr::rest=>active_indexed_frame s fr hp live kinds /\
forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds end.
Lemma waiting_frame_active {F}(s:state 64 F)fr hp live kinds:
waiting_indexed_frame s fr hp live kinds ->active_indexed_frame s fr hp live kinds.
Proof.
intros(Low & Room & n & i & In & B & Nd & Cur & _ & Data).
split;[exact Low|split;[exact Room|exists n,i;repeat first[assumption|split]]].
Qed.
Lemma resume_waiting_frames {F}(s:state 64 F)rest hp live kinds:
(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->indexed_walk_frames s rest hp live kinds.
Proof.
destruct rest as[|fr tail];[intros;exact Logic.I|intros All;split;[apply waiting_frame_active,All;left;reflexivity|intros;apply All;right;assumption]].
Qed.
End Qzb82.

Module Qzb83.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Theorem indexed_walk_start {F}(s t:state 64 F)h hp live kinds node ret:
mapped s ->guest_arenas s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post next,reached(function_body guestFn__node_rlp_fill)s fill_encoding_loop head /\
evaluate(fill_encoding_loop,head)=(None,post) /\packed_walk head fr[fr] /\indexed_walk_frames head [fr] next live kinds /\
w2n hp<=w2n next<=w2n heap_limit /\split_path_pool head h next live kinds /\
indexed_node_data head h live kinds /\guest_arenas head /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post.
Proof.
intros M Arena Pool Typed In Lay Node Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & Work & _ & _ & _ & Blocks & Graph & _).
pose proof Arena as(p & fp & sp & (P & _) & _ & Cap & _ & _ & _ & Al & _);rewrite Hp in P;injection P as <-.
assert(Low:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(returning_resumable_fill_walk _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia) (reached_root _ _) Run)
as(fr & head & post & next & At & Loop & Stack & Next & Data & Cur & Child & Old & Exit & Ar & next' & Next' & Grow).
unfold heap_ptr_at in Next;rewrite Next in Next';injection Next' as <-.
destruct(frame_indexed_pool s head h hp next live kinds Pool Typed Al (proj1 Grow) Next
(fun k K=>reached_fill_workspace s head _ k (proj1 M) At K)
(reached_domain _ _ _ _ At)(Qz63c.reached_byte_order _ _ _ _ At) Old)as(PH & DH).
assert(Frames:indexed_walk_frames head [fr] next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
exists fr,head,post,next;repeat first[assumption|split].
Qed.
End Qzb83.

Module Qzb84.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Qzb81 Qzb74 Qz72b Qz72a.
Theorem older_waiting_frame {F}(s t:state 64 F)fr hp next live kinds:
waiting_indexed_frame s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp \/w2n fr<=w2n a ->memory t a=memory s a) ->
waiting_indexed_frame t fr next live kinds.
Proof.
intros Old Grow Dom Be W;pose proof Old as(Low & Room & _).
apply(frame_waiting_indexed s t fr hp next live kinds Old).
- intros off O;apply W;right;rewrite frame_slot_offset by lia;lia.
- intros Susp;apply(suspended_compact_frame s t fr hp next live kinds Susp Grow Dom Be).
intros a [Fields|[Pos ->]];apply W.
+ right;destruct Fields as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
+ left;destruct Susp as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_length in Pos;unfold compact_bytes;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End Qzb84.

Module Qzb85.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qz3f3 Qz41d Qzb81 Qzb84 Qzaf Qz3f0 Qz3aa Qzb5c Qz428 Qz258 ProtectedGlobal.
Theorem scan_waiting_ancestors {F}(s u:state 64 F)hp fp sp fr rest live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp(fr::rest) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->evaluate(scan_choices,s)=(None,u) ->
arena_pointers u hp fp sp /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
(forall p,List.In p rest ->waiting_indexed_frame u p hp live kinds) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M (Hp & Fp & Sp) (_ & Cap & _ & _ & _ & _) (_ & Low & Top & Base & _ & _ & Tail) Lay Wait Run.
assert(G:forall key,List.In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key I;assert(Check:call_global_check key (preserves_key key 4) scan_choices=true)by(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity).
exact(full_globals_sound key _ (preserves_key_sound key 4) scan_choices Check s u None (proj1 M) Run). }
pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply frame_slot_offset;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,w2n a+8<=w2n hp \/w2n fr+48<=w2n a ->memory u a=memory s a).
{ intros a B;apply(scan_frame_cell s u fr a(proj1 M) Top);[intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia|exact Run]. }
split;[unfold arena_pointers;rewrite !G by(cbn;auto 8);auto|split].
- unfold keccak_scratch_layout in *;rewrite !G by(cbn;auto 8);exact Lay.
- split;[|intros;apply W;auto].
intros p I;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(older_waiting_frame s u p hp hp live kinds (Wait p I)(N.le_refl _) Dom Be).
intros a [Below|Above];apply W;[auto|right;pose proof(packed_links_above _ _ _ Tail p I);lia].
Qed.
End Qzb85.

Module Qzb86.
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
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz3f5.
Import Qz452 Qz455.
Import Qz3ef.
Theorem child_header_installs_node {F} (s t:state 64 F) q parent node hp fp:
mapped s ->arena_pointers s hp fp q ->ordered_arenas hp fp q ->has_word s(strlit "cf")q ->
has_word s(strlit "top")parent ->has_word s(strlit "child")node ->w2n q+48<=scratchEnd ->begin_input s node hp ->
evaluate(fill_push_tail,s)=(None,t) ->finish_data t q node.
Proof.
intros M P O Cf Top Child Room Input Run;destruct(child_header_installed s t q parent node Cf Top Child Run) as (u & Tail & L & G & C & Mem).
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _);pose proof(evaluate_invariants _ _ _ _ Tail) as (Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs s) by congruence.
assert(Mu:mapped u) by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as (_ & Fit & Low & Order & _).
assert(InputU:begin_input u node hp).
{ apply(begin_input_frame s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply Qz3ed.header_outside;[exact End|left;lia]. }
destruct(seq_done _ _ _ _ Tail) as (v & Call & Assign).
pose proof(begin_call_installs u v (Var Local(strlit "cf")) (Var Local(strlit "child")) q node hp fp q Mu
ltac:(unfold arena_pointers;rewrite G;exact P) O ltac:(cbn [eval];rewrite L;exact Cf) ltac:(cbn [eval];rewrite L;exact Child) ltac:(lia) Room InputU Call) as Data.
destruct(assignment_state _ _ _ _ Assign) as (value & Read & ->);exact Data.
Qed.
End Qzb86.

Module Qzb87.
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
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz3f5.
Import Qz452 Qz455.
Import Qz3ef.
Import Qzb86 Qz456 Qzff Qz99 Qz9a.
Theorem push_installs_node {F} (s t:state 64 F) hp fp sp frames node:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
has_word s(strlit "child")node ->begin_input s node hp ->evaluate(fill_push_arm,s)=(None,t) ->
let q:=scratch_base(n2w 48)sp in packed_walk t q(q::frames) /\memory t(q+n2w 8)%w=panSem.Word node /\finish_data t q node.
Proof.
intros M P O (Sp & Low & Top & Links) Child Input Run q;destruct P as (Hp & Fp & Sp0).
pose proof O as Bounds;destruct Bounds as (_ & Fit & Lo & Order & Height & _).
destruct(packed_child_push s t sp fp hp node frames (proj1 M) Sp Fp ltac:(unfold scratchStart in Lo;lia) Top Links Child Hp Fit Lo Run)
as (actual & _ & _ & _ & Packed & Cell & _).
rewrite fill_push_code in Run;destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
rewrite(proj1 M) in L;pose proof(mapped_preserved _ _ _ _ Alloc M) as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc) as (D & _ & BE & _).
destruct(scratch_frame_call s z hp fp sp pc ls sh v M (conj Hp(conj Fp Sp)) O L Alloc) as (-> & Pz & Oz & Room & Mem & G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in Fill end.
assert(K:has_word entry(strlit "cf")q /\has_word entry top_key(parent_of frames) /\has_word entry(strlit "child")node).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Cf & Parent & Ch).
assert(InputE:begin_input entry node hp).
{ apply(begin_input_frame s entry node hp Input D BE);[intros key [<-|[<-|[]]];change(globals entry) with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
change(w2n q+48<=w2n sp) in Room.
assert(Heap:finish_data u q node) by(exact(child_header_installs_node entry u q(parent_of frames)node hp fp Mz Pz Oz Cf Parent Ch ltac:(lia) InputE Fill)).
assert(H:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q)).
{ rewrite(full_globals_sound _ _ (preserves_key_sound _ 16) fill_push_tail push_tail_global entry u None (proj1 Mz) Fill);exact(proj2(proj2 Pz)). }
pose proof(proj1 Packed) as Pa;change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord actual)) in Pa;rewrite H in Pa;injection Pa as <-.
exact(conj Packed(conj Cell Heap)).
Qed.
End Qzb87.

Module Qzb88.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb79 Qzb71 Qzb76 Qzb87 Qz452 Qz455 Qz3f1 Qz384 Qz2e9 Qzb2 Qz3aa Qz9a Qz456 Qzff Qz99 Qzaf Qz8e9 Qz3f0 Qz1a0 Qz8a.
Theorem pushed_child_header_data {F}(s t:state 64 F)hp fp sp frames node live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
has_word s(strlit "child")node ->begin_input s node hp ->trie_blocks(w2n hp)live kinds ->live node ->
memory s node=Word(trie_block_tag(kinds node)) ->w2n sponge_frontier<=w2n hp ->evaluate(fill_push_arm,s)=(None,t) ->
let q:=scratch_base(n2w 48)sp in exists next,heap_ptr_at t next /\indexed_frame_data t q node next live kinds /\memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros M P O (Sp & Low & Top & Links) Child Input Blocks In Tag Floor Run q.
rewrite fill_push_code in Run;destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
rewrite(proj1 M)in L;pose proof(mapped_preserved _ _ _ _ Alloc M)as Mz;pose proof(evaluate_invariants _ _ _ _ Alloc)as(D & _ & BE & _).
destruct(scratch_frame_call s z hp fp sp pc ls sh v M P O L Alloc)as(-> & Pz & Oz & Room & Mem & G).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in Fill end.
assert(K:has_word entry(strlit "cf")q /\has_word entry top_key(parent_of frames) /\has_word entry(strlit "child")node).
{ unfold entry,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Cf & Par & Ch);change(w2n q+48<=w2n sp)in Room.
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame s entry node hp Input D BE);[intros key [<-|[<-|[]]];change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|intros;exact(f_equal(fun m=>m a)Mem)]. }
assert(Te:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory z node=Word(trie_block_tag(kinds node)));rewrite Mem;exact Tag).
pose proof O as(_ & Fit & _ & _ & High & _).
destruct(child_header_resumable entry u q (parent_of frames) node hp fp live kinds Mz Pz Oz Cf Par Ch ltac:(lia) Ie Blocks In Te Floor Fill)as(next & Next & Grow & Data).
pose proof Oz as(_ & _ & FL & FQ & _);change(w2n fp<=w2n q)in FQ;assert(LowQ:w2n heap_limit<=w2n q)by(change(w2n heap_limit)with scratchStart;lia).
pose proof(child_setup_cursor entry u q (parent_of frames)node hp (proj1 Mz) Cf Par Ch (proj1 Pz) Fit LowQ ltac:(unfold scratchEnd in High;change(w2n q+48<=18446744073709551616);lia) Fill)as Cur.
exists next;split;[exact Next|split;[|exact Cur]];unfold indexed_frame_data in *;destruct(kinds node);exact Data.
Qed.
End Qzb88.

Module Qzb89.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb6f Qzb87 Qz3f1 Qzb6d Qz936 Qzaf Qz1a0 Qz428 Qz452 Qz3f0 Qz384 Qz41a Qz72e Qz3f6 Qz258 ProtectedGlobal Qz1d1 Qz8b4.
Theorem push_indexed_pool {F}(s t:state 64 F)h hp fp sp live kinds frames node:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "child")node ->evaluate(fill_push_arm,s)=(None,t) ->
exists q next,packed_walk t q(q::frames) /\memory t(q+n2w 8)%w=Word node /\finish_data t q node /\
w2n hp<=w2n next<=w2n heap_limit /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out & dst & sec & H & _ & _ & _ & Work & _).
pose proof Ordered as(_ & Cap & Lo & Order & Upper & Al & _);pose proof Arena as(Hp & Fp & Sp).
assert(Low:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia).
destruct(push_installs_node s t hp fp sp frames node M Arena Ordered Stack Child
(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay) Run)as(Packed & Nd & Data).
pose proof Stack as(_ & _ & Top & Links).
destruct(packed_child_push s t sp fp hp node frames (proj1 M) Sp Fp ltac:(unfold scratchStart in Lo;lia) Top Links Child Hp Cap Lo Run)
as(q & _ & _ & _ & _ & _ & Old).
destruct(walk_heap_monotone fill_push_arm s t hp None ltac:(vm_compute;reflexivity) M Hp Cap Run Logic.I)as(next & Next & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k (preserves_key k 12) fill_push_arm=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(full_globals_sound k _ (preserves_key_sound k 12) fill_push_arm Check s t None (proj1 M) Run). }
destruct(frame_indexed_pool s t h hp next live kinds Pool Typed Al (proj1 Grow) Next Gl Dom Be (fun a B=>Old a(or_introl B)))as(P & D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End Qzb89.

Module Qzb8a.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzb81 Qzb6d Qz936 Qzaf Qz3f0 Qz1a0 Qz428 Qz8e9 Qz8b4 Qzb5c Qz384 Qzb87 Qz9a.
Theorem push_waiting_frames {F}(s t:state 64 F)h hp fp sp live kinds frames node:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "child")node ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
evaluate(fill_push_arm,s)=(None,t) ->
exists q next,packed_walk t q(q::frames) /\w2n hp<=w2n next<=w2n heap_limit /\
split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\indexed_walk_frames t(q::frames)next live kinds /\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o & d & sec & _ & _ & _ & Room & Work & _ & _ & _ & Blocks & Graph & _).
assert(Low:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n o+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low (proj1(proj2 Ord)) Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(pushed_child_header_data s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia) Run)as(heap & H & Data & Cur).
destruct(push_indexed_pool s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q & next & P & Nd & _ & Grow & Pnext & TypedNext & W).
pose proof Pnext as(_ & _ & _ & Np & _);unfold heap_ptr_at in H;rewrite H in Np;injection Np as <-.
pose proof(push_installs_node s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact & _);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as <-.
exists (scratch_base(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_ & Lower & _ & _ & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(older_waiting_frame s t p hp heap live kinds (Wait p Member)(proj1 Grow) Dom Be).
intros a [Older|Above];apply W;[left;exact Older|right;pose proof(packed_links_above _ _ _ (proj2(proj2(proj2 Stack))) p Member);lia].
Qed.
End Qzb8a.

Module Qzb8b.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Qzb80 Qzb5c Qzb6d Qz41a Qz3f0 Qz936 Qz923 Qz1a0 Qz452 Qz428 Qzb58 Qz432 Qz384 Qz463 Qz3aa Qzb2 Qzb57.
Theorem pop_indexed_pool {F}(s t:state 64 F)h hp (hdr:word64) live kinds node sp fr rest:
mapped s ->packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
live node ->w2n hdr<=w2n h ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
finish_data s fr node ->evaluate(fill_pop_arm,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\
packed_walk t sp rest /\(forall a,encoding_table_word(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(fill_finish_call,s)=(None,mid) ->forall a,List.In a(fr::rest) \/encoding_table_word(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(typed_finish_call_words s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(packed_pop_result s t sp fr rest (proj1 M) Packed (fun mid E a I=>W mid E a(or_introl I)) Run)as(Stack & _).
destruct(seq_done _ _ _ _ Run)as(mid & Fin & Pop);change(evaluate(fill_finish_call,s)=(None,mid))in Fin.
destruct(finish_indexed_pool s mid h hp live kinds fr node M Pool Typed Al Cap In Layout (proj1(proj2(proj2 Packed))) Nd Data Fin)
as(next & Grow & P & D).
destruct(assignment_state _ _ _ _ Pop)as(v & _ & ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End Qzb8b.

Module Qzb8c.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Qzb8b Qzb81 Qzb6d Qz41a Qzb57 Qz3f0 Qz936 Qz1a0 Qz452 Qz428 Qz384 Qzb2.
Theorem pop_waiting_frames {F}(s t:state 64 F)h hp (hdr:word64)live kinds node sp fr rest:
mapped s ->packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
live node ->w2n hdr<=w2n h ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
finish_data s fr node ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->
evaluate(fill_pop_arm,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\
packed_walk t sp rest /\(forall a,encoding_table_word(w2n hdr)a ->memory t a=memory s a) /\
forall p,List.In p rest ->waiting_indexed_frame t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(pop_indexed_pool s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)
as(next & Grow & P & T & S & Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(seq_done _ _ _ _ Run)as(mid & Fin & Pop);destruct(assignment_state _ _ _ _ Pop)as(v & _ & ->).
exact(finish_waiting_frames s mid rest h hp next live kinds node fr M (proj1(proj2(proj2 Stack))) Nd Pool In Cap (proj1 Grow) Lay Data Fin Rest).
Qed.
End Qzb8c.

Module Qzb8d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qz822 Qz2e9 Qz1d0 Qzb2 Qz936 Qz8e9.
Definition scan_needs_call:prog 64:=Call(Some(Some(Local,strlit "found"),None))(strlit "_node_needs_rlp")[Var Local(strlit "child")].
Lemma needs_null_return {F}(s t:state 64 F)ret:
has_word s(strlit "child")(n2w 0) ->evaluate(function_body guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
intros Ch;cbn[function_body guestFn__node_needs_rlp body].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];unfold has_word in Ch;rewrite Ch.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];intros [= <- _];reflexivity.
Qed.
Theorem scan_needs_child {F}(s t:state 64 F)(live:word64->Prop)child:
code s=guest_table ->has_word s(strlit "child")child ->(child=n2w 0 \/live child) ->evaluate(scan_needs_call,s)=(None,t) ->
has_word t(strlit "child")child /\(forall found,has_word t(strlit "found")found ->found<>n2w 0 ->live child).
Proof.
intros C Ch Maybe Run;destruct(returning_local_call s t (Some(strlit "found")) _ _ Run)as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
split;[unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Ch|].
intros found Fd NZ;destruct Maybe as[->|I];[|exact I].
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP guest_table(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(function_body guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
pose proof(needs_null_return (set_locals ls(dec_clock s)) u ret Arg Body)as ->;unfold has_word in Fd;rewrite Loc in Fd;cbn[restored_bindings]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as Eq;exfalso;apply NZ;symmetry;exact Eq.
Qed.
End Qzb8d.

Module Qzb8e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8e9 Qz8af Qz3c6 Qz419 Qz3ed.
Definition extension_scan:=match scan_choices with If _ ext _=>ext|_=>panLang.Skip end.
Theorem extension_scan_live {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=extension_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(extension_scan,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
(forall found,has_word t(strlit "found")found ->found<>n2w 0 ->exists c,has_word t(strlit "child")c /\live c).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(seq_done _ _ _ _ Take)as(x & Store & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Assign & Call).
destruct(Qz3ed.header_store s x (strlit "top")fr 16 (panLang.Const(n2w 1))(n2w 1) Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:has_word x(strlit "nd")n)by(unfold has_word;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(assignment_state _ _ _ _ Assign)as(v & Read & ->);pose proof(actual_frame_value x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold stored_edges in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:has_word en(strlit "child")c)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C)).
destruct(scan_needs_child en t live c Ce Ch Edge Call)as(CT & Live).
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;exact(conj CT(Live f Fd Non))].
rewrite(scan_readonly scan_needs_call en t None eq_refl Ce Call);change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
Qed.
End Qzb8e.

Module Qzb8f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qz3f3 Qz3f4 Qzb8e Qzf2 Qz1f Qz8e9.
Theorem pushed_parent_kind {F}(s t:state 64 F)k found:
has_word s(strlit "k")(trie_block_tag k) ->has_word s(strlit "found")(n2w 0) ->
evaluate(scan_choices,s)=(None,t) ->has_word t(strlit "found")found ->found<>n2w 0 ->
k=extension_block \/k=branch_block.
Proof.
intros Tag Zero Run Fd NZ;destruct k;try solve[auto];cbn[trie_block_tag]in Tag.
all:change(evaluate(If(Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run;
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;unfold has_word in Fd;rewrite Zero in Fd;injection Fd as E;exfalso;apply NZ;symmetry;exact E.
Qed.
End Qzb8f.

Module Qzb90.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Parameters.
Import Qzb6f Qz3f3 Qz41d Qzb6d Qz936 Qz1a0 Qz3f0 Qz384 Qz41a Qz258 ProtectedGlobal Qz1d1 Qzf2 Qzb2 Qz3aa.
Theorem scan_indexed_pool {F}(s t:state 64 F) h hp sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->
aligned 3 hp ->w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\split_path_pool t h hp live kinds /\indexed_node_data t h live kinds /\
forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out & dst & sec & Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply frame_slot_offset;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k (preserves_key k 4) scan_choices=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(full_globals_sound k _ (preserves_key_sound k 4) scan_choices Check s t None (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(frame_indexed_pool s t h hp hp live kinds Pool Typed Al (N.le_refl _) Ht Gl Dom Be Old)as(P & D).
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj P(conj D W))).
Qed.
End Qzb90.

Module Qzb91.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8e9 Qz8af Qz822 Qz3c6.
Definition scan_slot_expr:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma scan_selected_slot {F}(s:state 64 F)n i v:
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->eval s scan_slot_expr=Some v ->
v=ValWord(slot_at(memory s)n i).
Proof.
intros Nd Idx;set(addr:=Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qz434.slot_address n i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nd,Idx.
change(Some(ValWord(n+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(Qz434.slot_address n i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(slot_at(memory s)n i));cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f].
destruct(classical_dec _);[|discriminate];unfold slot_at;destruct(memory s _);intros [= <-];reflexivity.
Qed.
Theorem branch_scan_live_child {F}(s t:state 64 F)live kinds n i:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->i<16 ->evaluate(child_step,s)=(None,t) ->
has_word t(strlit "i")(n2w(i+1)) /\has_word t(strlit "child")(slot_at(memory s)n i) /\
(forall found,has_word t(strlit "found")found ->found<>n2w 0 ->live(slot_at(memory s)n i)).
Proof.
intros C Graph In K Nd Idx Small Run.
destruct(seq_done _ _ _ _ Run)as(x & Select & Rest);destruct(seq_done _ _ _ _ Rest)as(y & Inc & Call).
destruct(assignment_state _ _ _ _ Select)as(v & Read & ->);pose proof(scan_selected_slot s n i v Nd Idx Read)as ->.
destruct(assignment_state _ _ _ _ Inc)as(v & ReadI & ->).
assert(V:v=ValWord(n2w(i+1))).
{ change(eval (set_var (strlit "child")(ValWord(slot_at(memory s)n i))s)(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])=Some v)in ReadI;cbn[eval extra.OPT_MMAP set_var locals]in ReadI;rewrite Idx in ReadI.
change(Some(ValWord(n2w i+(n2w 1+n2w 0))%w)=Some v)in ReadI.
rewrite(proj1 WORD_ADD_0),word_add_n2w in ReadI;injection ReadI as <-;reflexivity. }
subst v;pose proof(proj2(Graph n In))as Edges;unfold stored_edges in Edges;rewrite K in Edges.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:has_word en(strlit "child")(slot_at(memory s)n i))by(unfold en,has_word;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(scan_needs_child en t live _ C Ch (Edges i Small) Call)as R;split;[|exact R].
unfold has_word;rewrite(framed_sound (strlit "i") scan_needs_call eq_refl _ _ _ Call Logic.I).
unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzb91.

Module Qzb92.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb91 Qzf2 Qz3f3 Qz1d1 Qzc Qz343 Qz8e9 Qz3c6.
Definition scan_live_selection {F}(s:state 64 F)(live:word64->Prop):=
forall found,has_word s(strlit "found")found ->found<>n2w 0 ->exists c,has_word s(strlit "child")c /\live c.
Theorem branch_scan_live_loop {F}(s t:state 64 F)live kinds n i:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->i<=16 ->scan_live_selection s live ->
evaluate(While child_guard child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\has_word t(strlit "i")(n2w j)) /\scan_live_selection t live.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s child_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact Sel]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(active_child_limit s w G Nz)as(j & J & Small);unfold has_word in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(signed_index(n2w i)<signed_index(n2w 16))in Small;unfold signed_index in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(branch_scan_live_child (dec_clock s) mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(scan_readonly child_step (dec_clock s) mid None eq_refl C Step)as Mem.
assert(Gm:holds(trie_graph_assertion kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:has_word mid(strlit "nd")n)by(unfold has_word;rewrite(framed_sound (strlit "nd") child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Sm:scan_live_selection mid live)by(intros f Fd Non;eexists;split;[exact Ch|exact(When f Fd Non)]).
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH (clock mid) ltac:(lia) mid t (i+1) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Gm In K Nm Next ltac:(lia) Sm E)
as((j & Bounds & Final) & Good);split;[exists j;split;[lia|exact Final]|exact Good].
Qed.
End Qzb92.

Module Qzb93.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb92 Qzf2 Qz3f3 Qz1d1 Qz8e9 Qz3c6 Qz419 Qz3ed Qz8a Qz2f5.
Definition branch_scan:=match scan_choices with If _ _ (If _ b _)=>b|_=>panLang.Skip end.
Theorem branch_scan_live {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(branch_scan,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\scan_live_selection t live.
Proof.
intros C Graph In K Nd Top Zero Cur B Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(actual_frame_value s _ fr 16 _ v Top Cur Read)as ->.
destruct(seq_done _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:has_word en(strlit "nd")n)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:has_word en(strlit "i")(n2w i))by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:scan_live_selection en live).
{ intros f Fd Non;unfold en,has_word in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(branch_scan_live_loop en mid live kinds n i C Graph In K Ne Ie B Init Loop)as((j & Bounds & Idx) & Sel).
assert(Tm:has_word mid(strlit "top")fr).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qz3ed.header_store mid u _ fr 16 (Var Local(strlit "i"))(n2w j) Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:has_word mid(strlit "found")f).
{ unfold has_word in Fd;rewrite leave_other_local in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good);exists c;split;[apply leave_word;[discriminate|unfold has_word;rewrite L;exact Ch]|exact Good].
Qed.
End Qzb93.

Module Qzb94.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzf2 Qz1f Qz384 Qzb92 Qzb93 Qzb8e Qz3f3 Qz3f4 Qz3c6 Qz8e9 Qz936 Qz3f0 Qz3aa.
Theorem indexed_scan_selection {F}(s t:state 64 F)h hp live kinds n fr sp rest i:
mapped s ->split_path_pool s h hp live kinds ->packed_walk s sp(fr::rest) ->w2n hp<=w2n heap_limit ->live n ->
has_word s(strlit "nd")n ->has_word s(strlit "k")(trie_block_tag(kinds n)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(scan_choices,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\scan_live_selection t live.
Proof.
intros M (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _) Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\scan_live_selection t live).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[trie_block_tag]in Tag.
all:change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(extension_scan,s)=(None,t))in Run.
apply(extension_scan_live s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
pose proof(packed_rlp_space _ _ _ Tail)as End;pose proof(w2n_lt hp);intro Eq;apply(f_equal w2n)in Eq.
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;unfold scratchEnd in End;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
all:change(evaluate(branch_select,s)=(None,t))in Run;cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(branch_scan_live s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qzb94.

Module Qzb95.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Parameters.
Import Qzb90 Qzb94 Qzb92 Qzb74 Qz72b Qz72a Qzb8e Qzb81 Qzb76 Qz3f3 Qz3f4 Qzf2 Qz1f Qz936 Qz8e9 Qzb6d Qz3f0 Qz3aa.
Theorem scan_indexed_frame {F}(s t:state 64 F)h hp sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->
aligned 3 hp ->w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
scan_live_selection t live /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(indexed_scan_selection s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(scan_indexed_pool s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_ & _ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold indexed_frame_data in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[trie_block_tag]in Tag;change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run.
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp hp live kinds Saved (N.le_refl _) Dom Be).
intros a [Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_bytes;unfold compact_length in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End Qzb95.

Module Qzb96.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Theorem indexed_scan_and_decision {F}(s u t:state 64 F)h hp (hdr:word64)fp sp fr rest live kinds node i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp(fr::rest) ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n hdr<=w2n h ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "nd")node ->has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->
evaluate(scan_choices,s)=(None,u) ->evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\
indexed_walk_frames t frames next live kinds /\forall a,encoding_table_word(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(scan_waiting_ancestors s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au & Lu & Wu & Old).
destruct(scan_indexed_pool s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su & Pu & Tu & _).
destruct(scan_indexed_frame s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du & (j & Bj & J) & Sel & Nu).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Hroom & _).
pose proof(mapped_preserved _ _ _ _ Scan M)as Mu.
assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;rewrite(framed_sound (strlit "nd") scan_choices eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(surviving_scalar s u scan_choices _ _ eq_refl Zero Scan)as(found & Fd).
change(evaluate(If(Cmp asm.NotEqual (Var Local(strlit "found"))(panLang.Const(n2w 0))) fill_push_arm fill_pop_arm,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(fill_pop_arm,u)=(None,t))in Choice.
destruct(pop_waiting_frames u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu
(resume_indexed_frame u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du) Wu Choice)as(next & Grow & P & T & S & W & Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(resume_waiting_frames t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found (n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(fill_push_arm,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c & Ch & Live).
pose proof(pushed_parent_kind s u (kinds node) found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:waiting_indexed_frame u fr hp live kinds).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|
split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(push_waiting_frames u t h hp fp sp live kinds (fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch
ltac:(intros p [<-|I];[exact Parent|exact(Wu p I)]) Choice)as(q & next & S & Grow & P & T & Frames & W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_ & Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End Qzb96.

Module Qzb97.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Theorem indexed_encoding_row {F}(s t:state 64 F)h hp (hdr:word64)sp fr rest live kinds:
mapped s ->guest_arenas s ->packed_walk s sp(fr::rest) ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->indexed_walk_frames s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->evaluate(rlp_walk,s)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\split_path_pool t h next live kinds /\indexed_node_data t h live kinds /\
indexed_walk_frames t frames next live kinds /\forall a,encoding_table_word(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M (heap & fp & ptr & (H & Fp & Sp) & Ord) Stack Pool Typed ((LowFr & Room & node & i & In & Bound & Ncell & Cur & Data) & Wait) Below Lay Run.
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);rewrite Hp in H;injection H as <-.
pose proof Stack as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
pose proof(actual_frame_value s _ fr 8 node nd Top Ncell Read)as ->.
destruct(normal_decl _ _ _ _ _ _ A)as(k & b & ReadK & B & ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=trie_block_tag(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(Kv:k=ValWord(trie_block_tag(kinds node)))by(apply(actual_frame_value u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(normal_decl _ _ _ _ _ _ B)as(c & d & [= <-] & D & ->);destruct(normal_decl _ _ _ _ _ _ D)as(f & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E)as(mid & Scan & Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(K:has_word en top_key fr /\has_word en(strlit "nd")node /\has_word en(strlit "k")(trie_block_tag(kinds node)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Pack:packed_walk en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(indexed_scan_and_decision en mid last h hp hdr fp sp fr rest live kinds node i M (conj Hp(conj Fp G)) Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)
as(frames & nextptr & next & Final & P & Ty & Walk & Older).
exists frames,nextptr,next;split;[repeat(apply packed_leave;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End Qzb97.

Module Qzb98.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzf2 Qz428 Qzb70 Qz257 Qz1d0.
Lemma fill_sponge_closed key:key=strlit "keccak_st" \/key=strlit "keccak_pad" ->
List.forallb(entry_ok key fill_workspace_callee)(functions guestAst)=true /\
keeps_key key fill_workspace_callee (function_body guestFn__node_rlp_fill)=true /\keeps_key key fill_workspace_callee rlp_walk=true.
Proof. intros [->| ->];vm_compute;auto. Qed.
Theorem reached_fill_sponge {F}(s t:state 64 F)p:
code s=guest_table ->reached(function_body guestFn__node_rlp_fill)s p t ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros C At (St & Pad & Static).
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(fill_sponge_closed key K)as(Closed & Root & _).
exact(proj2(reached_keeps_key key fill_workspace_callee Closed _ _ _ _ C Root At)). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
Theorem walk_sponge_layout {F}(s t:state 64 F):
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(rlp_walk,s)=(None,t) ->keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros C (St & Pad & Static) Run.
assert(G:forall key,key=strlit "keccak_st" \/key=strlit "keccak_pad" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key K;destruct(fill_sponge_closed key K)as(Closed & _ & Body).
exact(run_keeps_key key fill_workspace_callee Closed (rlp_walk,s) C Body None t Run). }
split;[rewrite G by auto;exact St|split;[rewrite G by auto;exact Pad|exact Static]].
Qed.
End Qzb98.

Module Qzb99.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb97 Qzb98 Qzb59 Qzb82 Qzb6d Qz936 Qz428 Qzaf Qz3f0 Qzf2 Qz3f6 Qz3aa Qzb57 Qzb2 Qzb55 Qz343.
Theorem returning_indexed_encoding_loop {F}(s t:state 64 F)h hp (hdr:word64)sp frames live kinds:
mapped s ->guest_arenas s ->packed_walk s sp frames ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->indexed_walk_frames s frames hp live kinds ->w2n hdr<=w2n h ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(fill_encoding_loop,s)=(None,t) ->forall a,encoding_table_word(w2n hdr)a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Typed Frames Below Layout E.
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
destruct(indexed_encoding_row (dec_clock s) u h hp hdr sp q rest live kinds M Arena Pack Pool Typed Frames Below Layout Run)
as(after & ptr & next & Pa & Po & Ty & Fs & Old).
assert(Mu:mapped u)by(exact(mapped_preserved _ (dec_clock s) _ _ Run M)).
assert(Au:guest_arenas u)by(exact(walk_keeps_arenas (dec_clock s) u None M Arena Run Logic.I)).
assert(Lu:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(exact(walk_sponge_layout (dec_clock s) u (proj1 M) Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Bound;rewrite(IH (clock u) Short u t next ptr after eq_refl Mu Au Pa Po Ty Fs Below Lu E a Bound);apply Old;exact Bound.
Qed.
End Qzb99.

Module Qzb9a.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb83 Qzb99 Qzb82 Qzb98 Qzb6d Qzb5a Qza4b Qz428 Qz936 Qz258 ProtectedGlobal Qza4f Qza1c Qzb57 Qz2ef Qzaf Qza02 Qz7cd Qz7ca Qza4a Qz1d0.
Theorem returning_indexed_fill_layout {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->guest_arenas s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
has_word s(strlit "node")node ->w2n hdr<=w2n h ->root_encoding_layout s hdr ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->root_encoding_layout t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Layout Run;pose proof Layout as(base & _ & _ & _ & Lay & Tab).
destruct(indexed_walk_start s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr & head & post & next & At & Loop & Stack & Frames & Grow & PH & DH & AH & Older & Exit).
pose proof(returning_indexed_encoding_loop head post h next hdr fr [fr] live kinds
(path_mapped _ _ _ _ M At) AH Stack PH DH Frames Low (reached_fill_sponge s head _ (proj1 M) At Lay) Loop)as Keep.
apply(fill_layout_from_table s t hdr ret M Layout Run).
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
- intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia.
Qed.
Definition typed_encoding_root {F}(s:state 64 F)h node:=exists hp live kinds,split_path_pool s h hp live kinds /\indexed_node_data s h live kinds /\live node.
End Qzb9a.

Module Qzb9b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qz1a0 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46 Qz61d.
Import Qz1e2 Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.

Import Qzb9a Qzb6d Qzb5a Qzaf Qza4b.
Definition typed_root_runtime {F}(root:prog 64)(start:state 64 F):=
(forall s hp,reached root start(function_body guestFn_node_rlp)s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier) /\
(forall en,reached root start(function_body guestFn__node_rlp_fill)en ->guest_arenas en).
Theorem typed_node_rlp_table {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_rlp)s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hdr<=w2n next /\w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table t hdr.
Proof.
intros M Low (Runtime & Arena) At Pool Typed In Nd T E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & Floor & _);destruct(Runtime s hp At Hp)as(Cap & Lay).
assert(Initial:root_encoding_layout s hdr)by(exists hp;repeat first[assumption|split|lia]).
assert(Result:root_encoding_layout t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(encoding_layout_frame s t hdr Mem Gl Dom Initial).
- apply(encoding_layout_frame z t hdr Mem Gl Dom);apply(returning_indexed_fill_layout en z h hp hdr live kinds node rv (path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
Theorem typed_uncached_table {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start node_hash_uncached s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(typed_node_rlp_table root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(allocate_root_digest_table after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End Qzb9b.

Module Qzb9c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qz923 Qz936 Qz754.
Import Qza4c Qza4d Qz9c9 Qz506 Qzc7 Qza49 Qz1e2 Qz8dd Qz269.

Import Qz61d Qzb9b Qza43 Qza45 Qzb6d Qz8af Qza48.
Theorem typed_node_hash_table {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(sponge_block_table last hdr);apply(typed_uncached_table root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
Theorem typed_nonempty_root_table {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Hlow Runtime At Pool Data In R Out Low Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:sponge_block_table z hdr).
{ exact(typed_node_hash_table root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(Qz422.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(sponge_block_table_frame after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qzfe.globals_check_sound _ copy_globals_env call eq_refl after u None C Copy);reflexivity end.
Qed.
Definition typed_root_handle {F}(s:state 64 F)h:=exists hp root live kinds,split_path_pool s h hp live kinds /\indexed_node_data s h live kinds /\memory s h=Word root /\live_child live root.
Theorem typed_index_root_table {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start(function_body guestFn_mpt_root)s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Hlow Runtime At (hp & root & live & kinds & Pool & Data & Cell & Valid) H O Low Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_frame s t h dst ret C H Cell O Fit E)as(G & Before).
apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(typed_nonempty_root_table origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Low Fit T Run).
Qed.
Theorem typed_index_tail_table {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start index_root_tail s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Low Fit T E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(typed_index_root_table origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(sponge_block_table_frame (set_locals(locals s)mid) released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End Qzb9c.

Module Qzb9d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qz923 Qz936 Qz8e9 Qzb6d Qzb48 Qzb6a Qz91e Qz8af Qz3c6 Qz44f Qz91d Qz8eb.
Definition indexed_root_fields {F}(s:state 64 F)h:=
exists root live kinds,memory s h=Word root /\live_child live root /\holds(trie_graph_assertion kinds live)(memory s) /\
indexed_node_data s h live kinds.
Lemma shared_child (left right:word64->Prop)c:
live_child left c ->live_child right c ->live_child(fun n=>left n /\right n)c.
Proof. unfold live_child;tauto. Qed.
Theorem join_indexed_root_fields {F}(s:state 64 F)h:indexed_path_graph s h ->indexed_root_fields s h ->typed_root_handle s h.
Proof.
intros(hp & out & dst & root & sec & live & kinds & Hp & Out & Dst & Room & Low & Dlow & High &
(Root & Sec) & Blocks & Graph & Valid & Paths & Height)
(r & nodes & tags & R & Vr & TypedGraph & (Value & Cache & Edges)).
rewrite Root in R;injection R as <-.
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n (A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(trie_graph_assertion kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold stored_edges in *;destruct(kinds n);try exact Logic.I.
- apply shared_child;assumption.
- intros i LT;apply shared_child;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High, I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key & len & Ptr & Len & V & Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(shared_child live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+ intros n I;exact(Cache n(proj2 I)).
+ intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End Qzb9d.

Module Qzb9e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4b Qza4c Qza4e.
Import Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.


Import Qzb9d Qzb9c Qzb9b Qz7cd Qza4a Qz7ca Qz7d9.
Theorem timed_typed_root_runtime {F}(start s t:state 64 F)ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start index_root_tail s ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->typed_root_runtime index_root_tail s.
Proof.
intros M Base Prior Saved At E Time;split.
- intros u hp Hit H;destruct(encoding_runtime_layout start u (function_body guestFn_node_rlp) M Base eq_refl (reached_trans _ _ _ _ _ _ At Hit))as((next & Hp & _ & Cap) & Lay).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-;auto.
- intros u Hit;pose proof(reached_exit_clock _ _ _ _ Hit)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(consumer_arenas start u (function_body guestFn__node_rlp_fill) lower M Base Prior Saved eq_refl (reached_trans _ _ _ _ _ _ At Hit) ltac:(lia)).
Qed.
Definition matched_builder_result {F}(s:state 64 F)hdr lower:=forall h head post,
heap_ptr_at s h ->w2n hdr<=w2n h ->empty_index_handle head h ->table_and_tree head hdr h ->
reached(function_body guestFn_build_mpt_indexed)s index_loop head ->has_word head(strlit "i")(n2w 0) ->
(forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) ->
(forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->
evaluate(index_loop,head)=(None,post) ->lower<=clock post ->indexed_root_fields post h.
Theorem typed_returning_indexed_builder_table input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
matched_builder_result s hdr lower ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros D start At Prior Saved Fill (mark & Hp & Low & Fit) Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B (reached_trans _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(function_body guestFn_build_mpt_indexed)s index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached Qz15.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(initialized_index_loop_closed input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key [<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
apply(typed_index_tail_table index_root_tail post post final mark hdr dst mark ret (path_mapped _ _ _ _ M Post) Low (timed_typed_root_runtime start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph (Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk)) Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End Qzb9e.

Module Qzb9f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzb48 Qz318 Qzb3d.
Lemma heap_buffer_indexed_value h ptr len:w2n sponge_frontier<=w2n ptr ->w2n ptr+8<=w2n h ->w2n h<=w2n heap_limit ->
w2n len<=heapEnd ->indexed_value_range h ptr len.
Proof.
intros Low Fit Cap Size;split;[exact Size|intro _Pos].
assert(Lane:w2n(byte_align ptr)=w2n ptr/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
change(w2n sponge_frontier)with 2701132496 in *;change(w2n heap_limit)with 2952790016 in Cap.
split;[apply heap_word_access;[change sourceBase with 2701131776;lia|change scratchStart with 2952790016;lia|unfold byte_align;apply aligned_align]|split;lia].
Qed.
Theorem withdrawal_indexed_value {F}(s:state 64 F)base h n k:
withdrawal_prefix s base n n(w2n h) ->w2n sponge_frontier<=w2n base ->w2n h<=w2n heap_limit ->k<n ->
exists ptr len,memory s(withdrawal_slot base k)=Word ptr /\memory s(withdrawal_slot base k+n2w 8)%w=Word len /\indexed_value_range h ptr len.
Proof.
intros Prefix Low Cap In;destruct(Prefix k In)as(ptr & size & Lo & Fit & Range & P & L).
exists ptr,(n2w size);split;[exact P|split;[exact L|apply heap_buffer_indexed_value;try lia]].
rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qzb9f.

Module Qzba0.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd.
Import Qz9d Qz8a Qz3ab Qzd6 Qz6b5 Qz6b4 Qz5fe Qz6a7 Qz197 Qz8e Qz8b Qz9c.
Definition split_pointers (mem:word64->word_lab 64)(arr p len:word64) count:=forall k,k<count ->
exists off,w2n off<=w2n len /\mem(arr+n2w(16*k))%w=Word(p+off)%w.
Lemma split_previous_pointers {F}(s t:state 64 F) arr p len prev curr j:
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "o")curr ->has_word s(strlit "prev")prev ->
w2n prev<=w2n curr ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->split_pointers(memory s)arr p len j ->
evaluate(if_previous,s)=(None,t) ->split_pointers(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold if_previous in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(signed_positive_index s k ltac:(lia) I)in E.
change(evaluate(previous_length_store,s)=(None,t))in E.
destruct(write_descriptor_length s t (strlit "i") "o" "prev" arr k curr prev A I O P Mono E)as(_ & Frame).
intros i Lt;destruct(Old i Lt)as(off & B & R);exists off;split;[exact B|rewrite Frame;[exact R|]].
intro Eq;apply(f_equal w2n)in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Theorem split_row_pointers {F}(s t:state 64 F) arr p len first prev j:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "prev")prev ->has_word s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->split_pointers(memory s)arr p len j ->
evaluate(split_row,s)=(None,t) ->split_pointers(memory t)arr p len (j+1) /\exists curr,has_word t(strlit "prev")curr /\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite split_row_shape in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Body & ->);destruct(op_returns_word _ _ _ _ Read) as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s) in *.
assert(O:has_word b(strlit "o")curr) by apply bind_same.
assert(K:forall key w,key<>strlit "o" ->has_word s key w ->has_word b key w) by(intros;apply bind_other;congruence).
destruct(seq_done _ _ _ _ Body) as(u & Check & Next).
destruct(split_order_normal b u curr first len prev C O (K (strlit "first") _ ltac:(discriminate) Fst) (K (strlit "len") _ ltac:(discriminate) L)
(K (strlit "prev") _ ltac:(discriminate) Pr) Check) as(Range & Same);subst u.
destruct(seq_done _ _ _ _ Next) as(z & Maybe & Rest).
pose proof(split_previous_pointers b z arr p len prev curr j (K (strlit "arr") _ ltac:(discriminate) A) (K (strlit "i") _ ltac:(discriminate) I) O
(K (strlit "prev") _ ltac:(discriminate) Pr) (proj1 Range) Limit ltac:(lia) Old Maybe)as Prior.
assert(Kept:forall key w,Qz8e.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(Qz8e.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(seq_done _ _ _ _ Rest) as(y & Ptr & Bumps).
assert(Oz:has_word z(strlit "o")curr) by(exact(Kept _ _ eq_refl O)).
assert(Pz:has_word z(strlit "p")p) by(exact(Kept _ _ eq_refl(K (strlit "p") _ ltac:(discriminate) P))).
pose proof(indexed_eval z (strlit "arr")(strlit "i") arr (n2w j) 16
(Kept _ _ eq_refl(K (strlit "arr") _ ltac:(discriminate) A)) (Kept _ _ eq_refl(K (strlit "i") _ ltac:(discriminate) I))) as Addr.
destruct(stored_word _ _ _ _ _ _ Addr (add_locals_eval z "p" "o" p curr Pz Oz) Ptr) as(_ & Written & Frame).
destruct(seq_done _ _ _ _ Bumps) as(f & Prev & Inc);destruct(assignment_state _ _ _ _ Prev) as(pv & V & ->).
change(eval y(loc "o")=Some pv) in V;assert(Oy:has_word y(strlit "o")curr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr)) in Oy;rewrite Oy in V;injection V as <-.
destruct(assignment_state _ _ _ _ Inc) as(iv & _ & ->);split.
- intros k B;change(exists off,w2n off<=w2n len /\memory y(arr+n2w(16*k))%w=Word(p+off)%w).
unfold indexed_word in Written,Frame;rewrite word_mul_n2w in Written,Frame;replace(j*16)with(16*j)in Written,Frame by lia.
destruct(N.eq_dec k j)as[->|Ne];[exists curr;split;[lia|exact Written]|].
destruct(Prior k ltac:(lia))as(off & Bound & Cell);exists off;split;[exact Bound|rewrite Frame;[exact Cell|]].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exists curr;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|lia].
Qed.
End Qzba0.

Module Qzba1.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz8e.
Import Qz76 Qzba0 Qz6b6 Qz5fe Qz6b4 Qz5cd.
Theorem split_loop_pointers {F} arr p len first n:forall (s t:state 64 F) j prev,
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->has_word s(strlit "first")first ->
has_word s(strlit "count")(n2w n) ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->split_pointers(memory s)arr p len j ->
evaluate(While split_loop_test split_row,s)=(None,t) ->split_pointers(memory t)arr p len n /\exists last,has_word t(strlit "prev")last /\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(split_count_guard s j n I Count Le Small) in E.
destruct(N.ltb_spec j n) as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn [ValWord negb] in E;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in E;cbn [negb] in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Bad;destruct r;try discriminate E;contradiction.
- destruct(split_row_pointers (dec_clock s) u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia) ltac:(lia) Old Row) as(Sizes & last & Prev & Last).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(K:forall key w,Qz8e.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(Qz8e.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) Sizes E).
Qed.
End Qzba1.

Module Qzba2.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz8e.
Import Qz600 Qzba1 Qzba0 Qz6b7 Qz6b6 Qz6b4 Qz5fe Qzc7 Qz99 Qz197 Qz8a Qz5cd Qz9d Qz6a7.
Theorem split_written_pointers {F}(s t:state 64 F) arr p len first n ret:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=split_answer arr n /\split_pointers(memory t)arr p len n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite split_after_reserve_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init) as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first)) by(apply bind_other;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->has_word s key w ->has_word b key w)
by(intros;unfold b;apply bind_other;[congruence|apply bind_other;congruence]).
destruct(Qzc7.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_pointers arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) Loop) as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,Qz8e.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(Qz8e.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku (strlit "arr") _ eq_refl Ab) as Au;pose proof(Ku (strlit "count") _ eq_refl Nb) as Nu;pose proof(Ku (strlit "len") _ eq_refl Lb) as Lu.
destruct(return_after_store _ _ _ _ _ _ Tail) as(y & Put & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ay:has_word y(strlit "arr")arr) by(unfold has_word;rewrite Ly;exact Au).
assert(Ny:has_word y(strlit "count")(n2w n)) by(unfold has_word;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn [split_result evaluate_body eval loc extra.OPT_MMAP] in End;rewrite Ay,Ny in End;cbn [option.OPTION_BIND option_map] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(split_pointers(memory y)arr p len n);destruct(N.eq_dec n 0) as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1) by(unfold k;lia);rewrite Eq in Nu.
destruct(write_descriptor_length u y (strlit "count") "len" "prev" arr k len last Au Nu Lu Prev (Bound ltac:(lia)) Put) as(W & Frame).
intros j J;destruct(Sizes j J)as(off & OffBound & Cell);exists off;split;[exact OffBound|rewrite Frame;[exact Cell|]].
intro D;apply(f_equal w2n)in D;unfold tx_length_cell in D;rewrite !frame_slot_offset in D by lia;lia.
Qed.
End Qzba2.

Module Qzba3.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qz5fc Qz601 Qz614 Qz6b9 Qzba2 Qzba0 Qz6b7 Qz6b4 Qz6b6 Qz600 Qz1a0 Qz197 Qz432 ProtectedGlobal Qz99 Qz5fe Qz8a.
Import ast.
Theorem allocated_split_pointers {F}(s t:state 64 F) hp p len first n ret:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=split_answer hp n /\split_pointers(memory t)hp p len n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val (proj1 M) eq_refl Run) as(arr & Ptr & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s arr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(heap_next hp(n2w n*n2w 16)%w)) in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end;pose proof(mapped_preserved _ _ _ _ Run M) as Mb.
assert(C:code b=guest_table) by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->has_word s k w ->has_word b k w) by(intros k w Ne V;unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(heap_next hp(n2w n*n2w 16)%w)) as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(split_written_pointers b fin hp p len first n ret C (bind_same _ _ _) (K (strlit "p") _ ltac:(discriminate) P)
(K (strlit "len") _ ltac:(discriminate) L)(K (strlit "first") _ ltac:(discriminate) Fst)(K (strlit "count") _ ltac:(discriminate) Nw) Small Cap ltac:(lia) Tail) as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(heap_next hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound (strlit "heap_ptr") _ (@routine_keeps_global_sound F (strlit "heap_ptr") 4) split_after_reserve eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma split_nonempty_pointers {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_nonempty,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=split_answer hp n /\split_pointers(memory t)hp p len n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(returning_sequence (ssz_check_at_head split_nonempty) split_first_decl _ _ _ eq_refl E) as(u & Low & Decl).
destruct(passed_ssz_guard_state s u _ (n2w 20)(proj1 M) Low) as(_ & ->).
destruct(returned_decl (strlit "first") One split_first_value split_first_tail _ _ _ Decl) as(v & z & R & Body & ->).
destruct(installed_split_first F s v R) as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s) in *.
destruct(returning_sequence (ssz_check_at_head split_first_tail) (Dec(strlit "count")One split_shift_count split_count_tail) _ _ _ eq_refl Body) as(w & Checked & Counted).
destruct(passed_ssz_guard_state b w _ (n2w 21)(proj1 M) Checked) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted) as(v & fin & Count & More & ->).
assert(Fb:has_word b(strlit "first")first) by apply bind_same.
cbn [split_shift_count loc eval] in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b) in *.
destruct(returning_sequence (ssz_check_at_head split_count_tail) split_array_site _ _ _ eq_refl More) as(y & Lim & Alloc).
destruct(passed_ssz_guard_state c y _ (n2w 22)(proj1 M) Lim) as(_ & ->).
assert(Small:w2n cnt<1073741824) by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->has_word s k w ->has_word c k w) by(intros;unfold c,b;apply bind_other;[congruence|apply bind_other;congruence]).
exists(w2n cnt);split;[exact Small|];exact(allocated_split_pointers c fin hp p len first (w2n cnt) ret M H Hi
(K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)(K (strlit "len") _ ltac:(discriminate) ltac:(discriminate) L)
ltac:(apply bind_other;[discriminate|exact Fb]) ltac:(rewrite n2w_w2n;apply bind_same) Small Cap Alloc).
Qed.
Theorem installed_split_pointers {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\split_pointers(memory t)arr p len n /\(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0) then n2w 1 else n2w 0))) by(cbn [loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn split_first_guard s) in E;change split_first_guard with (If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) in E;cbn [evaluate_body] in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s) with
|(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n heap_limit);lia]].
- change(match evaluate(panLang.Skip,s) with |(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn panLang.Skip s) in E;destruct(split_nonempty_pointers s t hp p len ret M H Hi P L Cap E) as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End Qzba3.

Module Qzba4.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Parameters.
Import Qzb48 Qzb9f Qzba3 Qz6b9 Qz6b6 Qzba0 Qz6b7 Qz1a0 Qz432 Qz6a7 Qz5fc.
Definition raw_descriptor_values {F}(s:state 64 F)arr h n:=forall j,j<n ->
exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr /\memory s(tx_length_cell arr j)=Word len /\indexed_value_range h ptr len.
Theorem installed_split_indexed_values {F}(s t:state 64 F)hp p len ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
w2n len<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n len+8<=w2n hp ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\raw_descriptor_values t arr hp n /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M Hp Cap P L Size Lo Top Run.
destruct(installed_split_lengths s t hp p len ret M Hp Cap P L Size Run)as(arr & n & A & B & Sizes & Loc & Floor).
destruct(installed_split_pointers s t hp p len ret M Hp Cap P L Size Run)as(arr' & n' & A' & B' & Ptrs & _).
rewrite A in A';unfold split_answer in A';injection A' as X Y;subst arr'.
rewrite !N.mod_small in Y by(change(dimword 64)with 18446744073709551616;lia);subst n'.
exists arr,n;split;[exact A|split;[exact B|split;[|auto]]].
intros j J;destruct(Sizes j J)as(bytes & Bound & Len);destruct(Ptrs j J)as(off & Small & Ptr).
exists(p+off)%w,(n2w bytes);split;[exact Ptr|split;[exact Len|]].
assert(Addr:w2n(p+off)%w=w2n p+w2n off)by(rewrite <-(n2w_w2n off)at 1;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply heap_buffer_indexed_value;[lia|lia|exact Cap|rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;change(2^32)with 4294967296 in Bound;lia|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]].
Qed.
Definition indexed_descriptor_values {F}(s:state 64 F)arr h n:=forall j,j<n ->
exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr /\memory s(tx_length_cell arr j)=Word len /\(indexed_value_range h ptr len /\ len<>n2w 0).
End Qzba4.

Module Qzba5.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzba4 Qzb9f Qzb3d Qz6a7 Qzb48 Qz1a0.
Definition indexed_descriptor_call {F}(s:state 64 F)(h arr:word64)n:=
heap_ptr_at s h /\has_word s(strlit "slice_arr")arr /\has_word s(strlit "n")(n2w n) /\n<=2^32 /\
w2n arr+16*n<=w2n h /\indexed_descriptor_values s arr h n.
Lemma indexed_values_raise h next ptr len:w2n h<=w2n(next:word64) ->indexed_value_range h ptr len ->indexed_value_range next ptr len.
Proof. intros G(S & V);split;[exact S|intros Pos;destruct(V Pos)as(D & Low & High);split;[exact D|split;[exact Low|lia]]]. Qed.
Theorem descriptor_values_frame {F}(s t:state 64 F)arr h base next n:
indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n(base:word64) ->w2n h<=w2n next ->
(forall a,w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_descriptor_values t arr next n.
Proof.
intros V Room Grow W j I;destruct(V j I)as(ptr & len & P & L & R & Nz);exists ptr,len;unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt base);lia);split;[exact P|split;[exact L|exact(conj(indexed_values_raise h next ptr len Grow R)Nz)]].
Qed.
Theorem withdrawal_descriptor_values {F}(s:state 64 F)base h n:
withdrawal_prefix s base n n(w2n h) ->w2n sponge_frontier<=w2n base ->w2n h<=w2n heap_limit ->
indexed_descriptor_values s base h n.
Proof.
intros P Low Cap j I;destruct(withdrawal_indexed_value s base h n j P Low Cap I)as(ptr & len & Ptr & Len & Range).
destruct(P j I)as(buf & bytes & _ & _ & Bound & _ & Length);rewrite Len in Length;injection Length as Eq.
assert(Nz:len<>n2w 0)by(intro Z0;rewrite Z0 in Eq;apply(f_equal w2n)in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold withdrawal_slot in Ptr,Len;rewrite(N.mul_comm j 16)in Ptr,Len;exists ptr,len;split;[exact Ptr|split;[|exact(conj Range Nz)]].
unfold tx_length_cell;rewrite <-word_add_n2w,WORD_ADD_ASSOC;exact Len.
Qed.
Theorem matched_descriptor_entry {F}(s head:state 64 F)h arr n:
indexed_descriptor_call s h arr n ->
(forall key,List.In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) ->
(forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->
has_word head(strlit "slice_arr")arr /\has_word head(strlit "n")(n2w n) /\indexed_descriptor_values head arr h n.
Proof.
intros(Hp & Arr & Count & Bound & Room & V) Keys Old;split;[unfold has_word;rewrite Keys by(cbn;auto);exact Arr|split].
- unfold has_word;rewrite Keys by(cbn;auto);exact Count.
- exact(descriptor_values_frame s head arr h h h n V Room (N.le_refl _) Old).
Qed.
End Qzba5.

Module Qzba6.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.
Import Qzb3d Qzb5f Qzb31 Qz2bf Qz2ef Qza2a Qz432 Qz1dd Qz1d6 Qz1e3 Qza02 Qz1d0 Qz5cd Qzc7 Qza29 Qz7ca Qz61d Qz9f9 Qz2c0 Qza19 Qz1ee.
Theorem header_withdrawal_descriptor_frame {F}(s t:state 64 F) hdr wd n ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")wd ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists base top u last,reached after_header_trie s withdrawal_builder_tail u /\
evaluate(withdrawal_builder_tail,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\has_word u(strlit "nwd")(n2w n) /\has_word u(strlit "wr")wd /\
heap_ptr_at u top /\w2n hdr<=w2n base /\w2n base+n*16+16<=w2n top /\w2n top<=w2n heap_limit /\
withdrawal_prefix u base n n(w2n top) /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\(sponge_block_table s hdr ->sponge_block_table u hdr).
Proof.
intros M Floor D Count Bound Run.
destruct(reached_withdrawal_array_frame s t hdr wd ret M Floor D Run)as(v & base & hp & head & last & Hit & Phase & Val & I & Nn & W & Array & Hp & Low & Room & Cap & Mem & Table).
rewrite Count in Val;injection Val as <-;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia).
change(evaluate(Seq withdrawals_loop withdrawal_builder_tail,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qzc7.seq_return_after withdrawals_loop _ head last ret (fun x y v X=>byte_flow_sound withdrawals_loop eq_refl x y _ X) Phase)as(u & Loop & Tail).
assert(Prefix:withdrawal_prefix head base n 0(w2n hp))by(intros k K;lia).
destruct(withdrawal_loop_descriptors head u base hp 0 n (path_mapped _ _ _ _ M Hit) Hp Cap ltac:(lia) Array I Nn ltac:(lia) Bound Prefix Loop)
as(top & Ht & TRange & Filled & Keys & Older).
exists base,top,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:has_word u(strlit "nwd")(n2w n)) by(unfold has_word;rewrite(framed_sound(strlit "nwd")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:has_word u(strlit "wr")wd) by(unfold has_word;rewrite(framed_sound(strlit "wr")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[exact Low|split;[lia|split;[lia|split;[exact Filled|]]]]]]].
split;[intros a Fit;rewrite Older by lia;rewrite Mem;reflexivity|].
intro Tab;apply(sponge_block_table_frame head u hdr hdr (Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.

Theorem header_withdrawal_descriptors {F}(s t:state 64 F) hdr wd n ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")wd ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists base top u last,reached after_header_trie s withdrawal_builder_tail u /\
evaluate(withdrawal_builder_tail,u)=(Some(panSem.Return ret),last) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\has_word u(strlit "nwd")(n2w n) /\has_word u(strlit "wr")wd /\
heap_ptr_at u top /\w2n hdr<=w2n base /\w2n base+n*16+16<=w2n top /\w2n top<=w2n heap_limit /\
withdrawal_prefix u base n n(w2n top) /\(sponge_block_table s hdr ->sponge_block_table u hdr).
Proof.
intros M Floor W N B Run;destruct(header_withdrawal_descriptor_frame s t hdr wd n ret M Floor W N B Run)
as(base & top & u & last & Hit & Phase & Arr & Num & Out & Hp & Lo & Room & Cap & Prefix & _ & Table).
exists base,top,u,last;repeat first[assumption|split].
Qed.
End Qzba6.

Module Qzba7.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Import Qz2c0 Qzb30.
Import Qzb31 Qzb32.
Import Qzb33 Qzb61 Qzb5e Qza14.
Import Qzb67 Qzb9e Qzba5 Qzba6.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->matched_builder_result entry hdr lower.
Theorem typed_withdrawals_trie input ctxt s0 k s t hdr wd (n:N) ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
descriptor_builder_results start hdr lower ->evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved Build E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_withdrawal_descriptors s t hdr wd n ret (path_mapped _ _ _ _ M At) Floor W Count CountBound E)
as(base & top & b & last & Hit & Phase & Arr & Nn & Wb & Hp & Before & Range & Limit & Prefix & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached after_header_trie s after_withdrawal_trie u) by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(reached_exit_clock _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(indexed_call_heap_floor b u args (w2n hdr)(proj1 Mb) Credit Call)|]]].
specialize(Table Tab).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")wd)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:indexed_descriptor_call entry top base n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(withdrawal_descriptor_values b base top n Prefix);[destruct Tab as(bs & tab & _ & _ & L & Lo & Hi & _);lia|exact Limit]. }
eapply(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved (Build entry top base n Enter Fields (fun _=>or_introl Before)) Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End Qzba7.

Module Qzba8.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qza16.
Import Qza14.
Import Qzb67 Qzba7 Qzb9e Qzba5 Qzba4.
Import Qz2c0 Qz12c Qzb0 Qz3b0.
Lemma returning_trie_descriptor_loads {F}(pre last:state 64 F)pl arr n ret:
has_word pre(strlit "pl")pl ->memory pre(pl+n2w 32)%w=Word arr ->memory pre(pl+n2w 40)%w=Word(n2w n) ->
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
eval pre(header_load(strlit "pl")32)=Some(ValWord arr) /\eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)).
Proof.
intros Pl Arr Count E;rewrite index_transactions_call in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(b & Call & _)end.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & v & mid & Args & _).
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(header_load(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(header_load(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(scalar_load_word _ _ _ X)as(wx & ->);destruct(scalar_load_word _ _ _ Y)as(wy & ->).
destruct(local_field_pointer _ _ _ _ X)as(px & Px & Ax);destruct(local_field_pointer _ _ _ _ Y)as(py & Py & Ay).
unfold has_word in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold gas_cell in Ax,Ay;rewrite Arr in Ax;rewrite Count in Ay;injection Ax as <-;injection Ay as <-;auto.
Qed.
End Qzba8.

Module Qzba9.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qza14.
Import Qzb67 Qzba7 Qzb9e Qzba5 Qzba4.
Theorem typed_transaction_trie input ctxt s0 k pre last hdr dst wd arr (n:N) mark ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
descriptor_builder_results start hdr lower ->lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\
evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\sponge_block_table b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved Build EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
rewrite index_transactions_call in Run.
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args) after_header_trie pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre after_header_trie b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:has_word b(strlit "wr")wd)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|]]]].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:indexed_descriptor_call entry mark arr n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
exact(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved (Build entry mark arr n Enter CallFields Order) Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qzba9.

Module Qzbaa.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df Qzb1.
Import Qza52 Qz8e0 Qza02.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5cd.
Import Qza60 Qza5f Qz926 Qz923.
Import Qza61 Qza7c Qza7a Qz7ca.

Import Qzb67 Qz45f Qz26 Qz1a0 Qz1d1 Qzb9d Qzba5 Qzba7 Qzb9e Qzba4 Qzb48 Qzb6d Qzb2a Qz8da Qz8e9 Qzc.
Definition descriptor_row_results {F}(start:state 64 F)hdr lower:=forall row t h arr n i,
reached Qz15.entry_call start trie_row row ->table_and_tree row hdr h ->indexed_root_fields row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(trie_row,row)=(None,t) ->lower<=clock t ->indexed_root_fields t h /\indexed_descriptor_values t arr h n.
Lemma empty_index_root_fields {F}(s:state 64 F)h:empty_index_handle s h ->indexed_root_fields s h.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & Root & _);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n []|split;[intros n off []|split;intros n []]]]].
Qed.
Theorem descriptor_rows_build input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
descriptor_row_results start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H & _ & _ & Bound & Room & _);unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
destruct(matched_descriptor_entry entry head mark arr n Call Keys Old)as(Arr & Count & V).
pose proof(reached_trans _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(internal_updates_closed start mark hdr lower M(declaration_base _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->table_and_tree s hdr mark ->
indexed_root_fields s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
evaluate(index_loop,s)=(None,t) ->indexed_root_fields t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Low Room Values (descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr arr D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) (Order ltac:(lia))) B ltac:(lia))as(Tu & Vu).
destruct Tree as(Graph & Tab & Hm);pose proof(timed_index_row_return input ctxt s0 k (dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Inv (empty_index_root_fields head mark Owned) Arr Count V Loop).
Qed.
End Qzbaa.

Module Qzbab.
Import Base.
Import words.
Import panSem.
Import Qzb48 Qz6a7 Qzba4.
Open Scope N_scope.

Class DescriptorPairCheck := { accept_pair : word 64 -> word 64 -> word 64 -> Prop }.
Definition positive_descriptor_check : DescriptorPairCheck :=
{| accept_pair := fun h ptr len => indexed_value_range h ptr len /\ len <> n2w 0 |}.

Definition tracked_indexed_descriptor_values `{check : DescriptorPairCheck} {F}
(s : state 64 F) (arr h : word 64) (n : N) := forall j, j < n ->
exists ptr len, memory s (arr+n2w(16*j))%w = Word ptr /\
memory s (tx_length_cell arr j) = Word len /\ @accept_pair check h ptr len.
End Qzbab.

Module Qzbac.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzba4 Qzb48 Qz8dd Qza53 Qz1d0 Qz89b Qz303 Qz269 Qz8b Qz6a7.
Definition descriptor_len_addr:exp 64:=Op asm.Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma successful_descriptor_load {F}(s:state 64 F)e a w v:
eval s e=Some(ValWord a) ->memory s a=Word w ->eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A Cell;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;intros [= <-];reflexivity|discriminate].
Qed.
Theorem indexed_setter_value {F}(s:state 64 F)arr h n j ls rt:
code s=guest_table ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "i")(n2w j) ->
indexed_descriptor_values s arr h n ->j<n ->Qz1d0.entry_call s(strlit "mpt_set")indexed_args setter_body ls rt ->
exists ptr len,has_word(set_locals ls(dec_clock s))(strlit "vptr")ptr /\has_word(set_locals ls(dec_clock s))(strlit "vlen")len /\(indexed_value_range h ptr len /\len<>n2w 0).
Proof.
intros C Arr I V J (vs & Args & Look & _);destruct(V j J)as(ptr & len & P & L & Range).
assert(Pa:eval s trie_index=Some(ValWord(arr+n2w(16*j))%w)).
{ unfold trie_index;rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s descriptor_len_addr=Some(ValWord(tx_length_cell arr j))).
{ cbn[descriptor_len_addr eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");panLang.Load One trie_index;panLang.Load One descriptor_len_addr]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "m"))),(eval s(Var Global(strlit "mpt_key_scratch"))),(eval s(Var Local(strlit "klen")));try discriminate Args.
destruct(eval s(panLang.Load One trie_index))as[pointerValue|]eqn:Pr;[|discriminate];destruct(eval s(panLang.Load One descriptor_len_addr))as[lengthValue|]eqn:Le;[|discriminate].
pose proof(successful_descriptor_load s _ _ _ _ Pa P Pr)as ->;pose proof(successful_descriptor_load s _ _ _ _ La L Le)as ->;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate].
exists ptr,len;split;[|split;[|exact Range]];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qzbac.

Module Qzbad.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936.
Theorem frame_high_root_fields {F}(s t:state 64 F)h:
typed_root_handle s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp & root & live & kinds & (_ & _ & _ & H & _ & _ & _ & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & R & In) W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local (trie_graph_assertion kinds live)(memory s)(memory t) G Graph)|]]].
split.
- apply(holds_local (trie_value_assertion h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(trie_minimum_block(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qzbad.

Module Qzbae.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
sponge_block_table s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst guest_table evaluate.

Import Qzbad Qzb9d Qzba4 Qzb9c Qzb48 Qz6a7.
Theorem indexed_row_descriptor_frame {F}(row st:state 64 F)h arr dst i n:
code row=guest_table ->has_word row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
typed_root_handle row h ->follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
indexed_root_fields st h /\indexed_descriptor_values st arr h n /\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia) Run)as(width & Limit & _ & G & Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(frame_high_root_fields row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr & len & P & L & R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr /\memory z(tx_length_cell arr j)=Word len /\(indexed_value_range h ptr len /\len<>n2w 0)).
unfold tx_length_cell in *;rewrite !Older by(rewrite frame_slot_offset;pose proof(w2n_lt h);lia);auto.
Qed.
End Qzbae.

Module Qzbaf.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qza53 Qza2a Qza52 Qza02 Qz2ef Qz26 Qz15 Qz432 Qz45f Qz8a0 Qz8d2.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza5a Qz9c9 Qzc7 Qz303 Qz1e2.
Import Qza5f Qza5d Qza51 Qz923 Qz926 Qz8e0 Qz22 Qzb1.
Local Opaque guestAst guest_table evaluate.
Import Qza7b Qza7a Qz7ca Qza60.

Import Qzbaa Qzbac Qzbae Qzb9d Qzb48 Qzb9c Qzba4 Qza5c Qz8d9 Qzb9e Qza52.
Definition tracked_descriptor_setter_effect `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,
reached Qz15.entry_call start setter_body s ->has_word s(strlit "m")h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->(indexed_value_range h ptr len /\len<>n2w 0) ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->hash_before_block s ->sponge_block_table s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
indexed_root_fields t h /\tracked_indexed_descriptor_values t arr h n.
Definition descriptor_setter_effect {F} := @tracked_descriptor_setter_effect positive_descriptor_check F.
Theorem descriptor_rows_via_setter input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
descriptor_setter_effect start lower ->descriptor_row_results start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen (Graph & Tr & Hr) Fields Ar Count Ix LT Bound Low Room Values (key & Key & Safe) Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
pose proof(block_table_at_row_setter input ctxt s0 k row st hdr (n2w i) D Seen Ix Tr Path)as T.
pose proof(indexed_setter_hash_order input ctxt s0 k row st (n2w i) D Seen Ix Path)as Order.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz1d0.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz15.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
(join_indexed_root_fields row h Graph Fields) Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
exact(Effect (set_locals ls(dec_clock st)) mid h hdr arr n ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End Qzbaf.

Module Qzbb0.
Import Qzbab.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz8af Qz8e3 Qzba4 Qz6a7.
Definition typed_returned_node {F}(s:state 64 F) h r:=exists hp live kinds,
split_path_pool s h hp live kinds /\indexed_node_data s h live kinds /\live_child live r.
Theorem tracked_publish_typed_indexed_root `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h root ret arr n:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->typed_returned_node s h root ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_root_fields t h /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros Hm Root (hp & live & kinds & (_ & _ & _ & H & _ & _ & Room0 & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & In) Desc Size Run.
destruct(setter_store_trace s t h root ret Hm Root Run)as(_ & _ & Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr & len & P & L & Range);exists ptr,len;unfold tx_length_cell in *.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local (trie_graph_assertion kinds live)(memory s)(memory t) G Graph)|]]].
split.
- apply(holds_local (trie_value_assertion h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(trie_minimum_block(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qzbb0.

Module Qzbb1.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Theorem frame_window_root_fields {F}(s t:state 64 F)h base:
typed_root_handle s h ->heap_ptr_at s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp & root & live & kinds & (_ & _ & _ & H & _ & _ & Room0 & _ & _ & High & _ & Blocks & Graph & _) & (V & C & E) & R & In) Hb W;unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & I & Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local (trie_graph_assertion kinds live)(memory s)(memory t) G Graph)|]]].
split.
- apply(holds_local (trie_value_assertion h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Room & _);exact(Fit n off I Room).
- split.
+ apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n & I & ->);apply Fit;[exact I|pose proof(trie_minimum_block(kinds n));lia].
+ intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
* intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qzbb1.

Module Qzbb2.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz8eb Qz8e6 Qz8e9 Qz8ea.
Import Qz8ec.
Import Qz923 Qz924 Qz921.
Import alignment.
Import Qz91d Qz91e Qz8aa Qz893.
Local Opaque guestAst.
Import Qzbb1 Qzb9c Qzb9d Qzba4 Qz6a7 Qz1a0 Qzb48 Qz936.
Theorem setter_binding_window {F}(start st before:state 64 F) handle hp out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_body st ->
has_word st(strlit "m")handle ->heap_ptr_at st hp ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->child_run setter_body st setter_root_site before ->
forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Edge;unfold heap_ptr_at in Hp.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
assert(Window:forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
Theorem tracked_setter_binding_fields `{pair_check : DescriptorPairCheck} {F}(start st before:state 64 F) h arr n out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_body st ->
has_word st(strlit "m")h ->typed_root_handle st h ->tracked_indexed_descriptor_values st arr h n ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n arr ->w2n arr+16*n<=w2n h ->
child_run setter_body st setter_root_site before ->indexed_root_fields before h /\tracked_indexed_descriptor_values before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp & root & live & kinds & Pool & Data & R & I).
pose proof Pool as (_ & _ & _ & Hp & _ & _ & Room & _).
pose proof(setter_binding_window start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(frame_window_root_fields st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr & len & P & L & Range);exists ptr,len;unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);auto.
Qed.
End Qzbb2.

Module Qzbb3.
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
Import alignment.
Import Qzd Qzf Qz1a0 Qz9b Qz428 Qz2c1 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8a3 Qz258 Qz11.
Import list.
Import Qz8a4 Qz1d0 Qz257 Qz45d Qz248 Qz5d7 Qz5d5 Qz30a Qz30b Qz309 Qz432 Qz306 Qz1ee Qz30f Qz1e2 ProtectedGlobal Qz255 Qz1d1 Qzc7.
Import extra.
Import Parameters.
Import Qz8a5 Qz45c Qz45a Qzaf Qz45b Qz459 Qz15 Qz11 Qz14 Qz1e2.
Import Qz8a6 Qz8a0 Qz45e Qz428.
Import Qz8a7 Qz633 Qz508 Qz382 Qzed Qz383.


Lemma ssz_initial_floor {F}(c d:state 64 F) low:
mapped c ->allocated_through low(globals c) ->evaluate(mpt_ssz_start,c)=(None,d) ->allocated_through low(globals d).
Proof.
intros M A E;apply(credit_check_sound _ (unrelated_heap_floor low) _ (extend_credit_env _ (unrelated_heap_floor low) floor_base (strlit "ssz_init") (floor_base_sound low)) mpt_ssz_start ltac:(vm_compute;reflexivity) c d None M A E Logic.I).

Qed.
Theorem setter_hash_above_sponge {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached Qz15.entry_call start p u ->
forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n sponge_frontier<=w2n out.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_setter_site first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_setter_site sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_setter_site sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_setter_site mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_setter_site mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & Order & Stable).
destruct(Stable setter_site (proj2 setter_scratch_checks) p u T5 Mark) as(Val & Span).
intros actual Eq;rewrite Val in Eq;injection Eq as <-.
destruct(ssz_initial_floor c d _ Mc (post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) SSZ)as(cur & Cursor & Bound & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in Cursor;injection Cursor as <-;lia.
Qed.
End Qzbb3.

Module Qzbb4.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qz923 Qz936 Qz8e9 Qzb6d Qzb48 Qzb6a Qz91e Qz8af Qz3c6 Qz44f Qz91d Qz8eb.
Import Qzb9d Qzbb0 Qz926.
Definition returned_node_fields {F}(s:state 64 F)h root:=exists nodes tags,live_child nodes root /\holds(trie_graph_assertion tags nodes)(memory s) /\indexed_node_data s h nodes tags.
Lemma null_returned_node_fields {F}(s:state 64 F)h:returned_node_fields s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n []|split;[intros n off []|split;intros n []]].
Qed.
Theorem join_returned_node_fields {F}(s:state 64 F)h root:
path_returned_root s h root ->returned_node_fields s h root ->typed_returned_node s h root.
Proof.
intros(hp & out & dst & sec & live & kinds & Hp & Out & Dst & Room & Low & Dlow & High & Sec & Blocks & Graph & Valid & Paths & Height)
(nodes & tags & Vr & TypedGraph & (Value & Cache & Edges)).
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n (A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(trie_graph_assertion kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold stored_edges in *;destruct(kinds n);try exact Logic.I.
- apply shared_child;assumption.
- intros i LT;apply shared_child;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High, I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key & len & Ptr & Len & V & Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(shared_child live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+ intros n I;exact(Cache n(proj2 I)).
+ intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End Qzbb4.

Module Qzbb5.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import SourceSemantics Parameters.
Import Qzb6e Qzb48 Qz8e9 Qz3c6.
Definition node_value_fields h kind (m:word_heap)(node:word64):=
forall off,trie_value_offset kind=Some off ->ordinaryDomain(node+n2w off)%w /\ordinaryDomain(node+n2w(off+8))%w /\
indexed_value_range h(theWord(m(node+n2w off)%w))(theWord(m(node+n2w(off+8))%w)).
Lemma extend_indexed_values h base live kinds kind before after:
trie_blocks(w2n base)live kinds ->holds(trie_value_assertion h kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->node_value_fields h kind after base ->
holds(trie_value_assertion h(extended_kind kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Blocks V Keep New.
assert(V':holds(trie_value_assertion h kinds live)after).
{ eapply(holds_local _ before after);[|exact V];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & In & -> & Limit & _).
pose proof(proj1 Blocks n In);pose proof(w2n_lt base);apply Keep;rewrite frame_slot_offset;lia. }
intros n off [In| ->] Kind.
- assert(D:n<>base)by(intro Eq;subst n;pose proof(proj1 Blocks base In);destruct(kinds base);cbn[trie_block_bytes]in *;lia).
unfold extended_kind in Kind;destruct(decide _)in Kind;[contradiction|];exact(V' n off In Kind).
- unfold extended_kind in Kind;destruct(decide _)in Kind;[exact(New off Kind)|contradiction].
Qed.


Lemma empty_value_range h:indexed_value_range h(n2w 0)(n2w 0).
Proof. split;[vm_compute;discriminate|discriminate]. Qed.
End Qzbb5.

Module Qzbb6.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzbb5 Qzb6e Qzb48 Qz8e9 Qz88f Qz3c6 Qz1a0 Qzd9 Qz318.
Theorem new_branch_indexed_values {F}(s t:state 64 F)h hp live kinds ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->aligned 3 hp ->
trie_blocks(w2n hp)live kinds ->holds(trie_value_assertion h kinds live)(memory s) ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(trie_value_assertion h(extended_kind kinds hp branch_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H (Lo & Cap) Al Blocks V Run.
destruct(branch_fresh s t hp ret (proj1 M) H Cap Al Run)as(R & Room & Fit & G & Keep).
destruct(new_branch_fields s t hp ret (proj1 M) H Cap Al Run)as(_ & Zero).
split;[exact R|apply(extend_indexed_values h hp live kinds branch_block (memory s)(memory t) Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as <-;change(ordinaryDomain(hp+n2w 160)%w /\ordinaryDomain(hp+n2w 168)%w /\
indexed_value_range h(theWord(memory t(hp+n2w 160)%w))(theWord(memory t(hp+n2w 168)%w))).
assert(D:forall j,0<j<22 ->ordinaryDomain(hp+n2w(8*j))%w).
{ intros j J;change(w2n heap_limit)with 2952790016 in Fit;assert(P:w2n(hp+n2w(8*j))%w=w2n hp+8*j)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+8*j) mod 8=0);lia]. }
split;[exact(D 20 ltac:(lia))|split;[exact(D 21 ltac:(lia))|]].
change(160)with(8*20);change(168)with(8*21);rewrite(Zero 20 ltac:(lia)),(Zero 21 ltac:(lia));apply empty_value_range.
Qed.
Theorem new_extension_indexed_values {F}(s t:state 64 F)h hp live kinds nib len child ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->trie_blocks(w2n hp)live kinds ->
holds(trie_value_assertion h kinds live)(memory s) ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(trie_value_assertion h(extended_kind kinds hp extension_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Blocks V Ni Nl Ch Run.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_fresh s t hp ret (proj1 M) H Cap Sc Run)as(R & Room & Fit & G & Keep).
split;[exact R|apply(extend_indexed_values h hp live kinds extension_block (memory s)(memory t) Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;discriminate Eq.
Qed.
End Qzbb6.

Module Qzbb7.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz318 Qzd9 Qzbb6 Qz88f.
Import Parameters SourceSemantics.
Import alignment.
Lemma fresh_cache_domain(hp:word 64):sourceBase<=w2n hp ->w2n hp+24<=w2n heap_limit ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w.
Proof.
intros Lo Cap Al;change(w2n heap_limit)with 2952790016 in Cap.
assert(P:w2n(hp+n2w 16)%w=w2n hp+16)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;change((w2n hp+16) mod 8=0);lia].
Qed.
Theorem fresh_indexed_node_data {F}(s t:state 64 F)h hp live kinds k:
trie_blocks(w2n hp)live kinds ->indexed_node_data s h live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
holds(trie_value_assertion h(extended_kind kinds hp k)(fun x=>live x \/x=hp))(memory t) ->
aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
(match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp
|branch_block=>forall i,i<16 ->slot_at(memory t)hp i<>hp end) ->
indexed_node_data t h(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros Blocks (_ & Cache & Edges) W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->extended_kind kinds hp k n=kinds n).
{ intros n I;unfold extended_kind;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite frame_slot_offset;pose proof(w2n_lt hp);lia. }
split.
- intros n [I| ->];[|auto]. destruct(Cache n I)as(A & Dom & Bound).
rewrite Fit;[auto|exact I|pose proof(trie_minimum_block(kinds n));lia].
- intros n [I| ->];[|unfold extended_kind;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+ rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+ intros i B;unfold slot_at,Qz434.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem fresh_indexed_branch_data {F}(s t:state 64 F)h hp live kinds ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->aligned 3 hp ->
trie_blocks(w2n hp)live kinds ->indexed_node_data s h live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\indexed_node_data t h(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M H (Lo & Cap) Al Blocks Data Run.
destruct(new_branch_indexed_values s t h hp live kinds ret M H (conj Lo Cap) Al Blocks (proj1 Data) Run)as(R & V).
destruct(branch_fresh s t hp ret (proj1 M) H Cap Al Run)as(_ & Room & Fit & _ & Keep).
destruct(new_branch_fields s t hp ret (proj1 M) H Cap Al Run)as(_ & Zero).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with (8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold slot_at,Qz434.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End Qzbb7.

Module Qzbb8.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzbb5 Qzb6e Qzb48 Qz8e9 Qz888 Qz3c6 Qz1a0 Qz41f Qz8d5.
Lemma leaf_publishes_value_fields {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 48)%w=Word ptr /\memory t(hp+n2w 56)%w=Word len.
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);destruct(leaf_tail_exact entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as (Kind & Field & Length).
split;assumption.
Qed.
Theorem new_leaf_indexed_values {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n h<=w2n hp ->
trie_blocks(w2n hp)live kinds ->holds(trie_value_assertion h kinds live)(memory s) ->indexed_value_range h ptr len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\holds(trie_value_assertion h(extended_kind kinds hp leaf_block)(fun x=>live x \/x=hp))(memory t).
Proof.
intros M H Cap Floor Blocks V Range Nib Nlen Ptr Len Run.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(leaf_fresh s t hp ret (proj1 M) H Cap Sc Run)as(R & Fit & Bound & G & Keep).
destruct(leaf_publishes_value_fields s t hp nib nlen ptr len ret (proj1 M) H Nib Nlen Ptr Len Run)as(P & L).
destruct(fresh_leaf_layout s t hp nib nlen ptr len ret M H Cap Nib Nlen Ptr Len (proj1 Range)
ltac:(intro Pos;destruct(proj2 Range Pos)as(D & _ & End);rewrite(proj2 M);split;[exact D|lia]) Run)
as(_ & v & n & f & _ & _ & _ & _ & Pd & Ld & _).
split;[exact R|apply(extend_indexed_values h hp live kinds leaf_block (memory s)(memory t) Blocks V)].
- intros a Low;apply Keep;left;lia.
- intros off Eq;injection Eq as <-;change(ordinaryDomain(hp+n2w 48)%w /\ordinaryDomain(hp+n2w 56)%w /\
indexed_value_range h(theWord(memory t(hp+n2w 48)%w))(theWord(memory t(hp+n2w 56)%w))).
rewrite P,L;rewrite(proj2(mapped_preserved _ _ _ _ Run M))in Pd,Ld;auto.
Qed.
End Qzbb8.

Module Qzbb9.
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
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz888 Qz8ad Qz9b Qz1a0.
Lemma leaf_tail_cache {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.

match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem leaf_allocation_cache {F}(s t:state 64 F)hp nib nlen ptr len ret:
code s=guest_table ->heap_ptr_at s hp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C H Ni0 Nl0 P0 L0 Run;unfold heap_ptr_at in H.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Ptr & Len);exact(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl Ptr Len Tail).
Qed.
Lemma ext_tail_cache {F} (s t:state 64 F) base nib nlen child ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "child")child ->
evaluate(node_tail guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0) /\memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)ext_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") ext_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;
match goal with |-memory t ?a=_=>specialize(W a);cbn [ext_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ch in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem ext_allocation_cache {F}(s t:state 64 F)hp nib nlen child ret:
code s=guest_table ->heap_ptr_at s hp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C H Ni0 Nl0 Ch0 Run;unfold heap_ptr_at in H.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 56) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Child);exact(ext_tail_cache entry u hp nib nlen child ret Nd Ni Nl Child Tail).
Qed.
End Qzbb9.

Module Qzbba.
Import Qzbab.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz318 Qzd9 Qzbb6 Qz88f.
Import Parameters SourceSemantics.
Import alignment.
Import Qzbb7 Qzbb8 Qzbb9 Qzb48 Qzba4 Qz6a7.
Lemma tracked_fresh_frames_descriptors `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp arr n size ret:
fresh_node s t hp size ret ->tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->w2n h<=w2n hp ->tracked_indexed_descriptor_values t arr h n.
Proof.
intros(_ & _ & _ & _ & Keep) V Fit Low j J;destruct(V j J)as(ptr & len & P & L & R);exists ptr,len;unfold tx_length_cell in *.
rewrite !Keep by(left;rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);auto.
Qed.


Theorem fresh_indexed_leaf_data {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->aligned 3 hp ->w2n h<=w2n hp ->
trie_blocks(w2n hp)live kinds ->indexed_node_data s h live kinds ->indexed_value_range h ptr len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\indexed_node_data t h(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M H (Lo & Cap) Al Low Blocks Data Range Ni Nl P L Run.
destruct(new_leaf_indexed_values s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks (proj1 Data) Range Ni Nl P L Run)as(R & V).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(leaf_fresh s t hp ret (proj1 M) H Cap Sc Run)as(_ & Room & Fit & _ & Keep).
pose proof(leaf_allocation_cache s t hp nib nlen ptr len ret (proj1 M) H Ni Nl P L Run)as Z.
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem fresh_indexed_extension_data {F}(s t:state 64 F)h hp live kinds nib nlen child ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->aligned 3 hp ->
trie_blocks(w2n hp)live kinds ->indexed_node_data s h live kinds ->child<>hp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\indexed_node_data t h(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M H (Lo & Cap) Al Blocks Data Old Ni Nl Ch Run.
destruct(new_extension_indexed_values s t h hp live kinds nib nlen child ret M H Cap Blocks (proj1 Data) Ni Nl Ch Run)as(R & V).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_fresh s t hp ret (proj1 M) H Cap Sc Run)as(_ & Room & Fit & _ & Keep).
destruct(ext_allocation_cache s t hp nib nlen child ret (proj1 M) H Ni Nl Ch Run)as(Z & Edge).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End Qzbba.

Module Qzbbb.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz92d Qzbb4 Qzbba Qzb48 Qzba4 Qzb6d Qzb9c Qzbb0 Qz1a0 Qz8e4 Qz2ef.
Local Opaque guestAst evaluate guest_table.
Theorem tracked_typed_path_leaf_result `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h nib nlen ptr len ret arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
indexed_buffer s h nib nlen ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
indexed_value_range h ptr len ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(path_leaf_result start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r & R & Struct).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_leaf) M B eq_refl At)as(hp & H & Low & Cap & Al).
destruct Buf as(hp0 & out & dst & old & sec & live & kinds & (P & _ & _ & Head & _) & _);rewrite H in P;injection P as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:trie_blocks(w2n hp)empty tags)by(split;[intros n []|intros a b []]).
assert(Data:indexed_node_data s h empty tags)by(split;[intros n off []|split;intros n []]).
destruct(fresh_indexed_leaf_data s t h hp empty tags nib nlen ptr len ret Ms H (conj Low Cap) Al ltac:(lia) Blocks Data Range Ni Nl Ptr Len Run)as(R' & More).
rewrite R in R';injection R' as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t r ret (proj1 Ms) H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(join_returned_node_fields t h r Struct)|exact(tracked_fresh_frames_descriptors s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(extended_kind tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x [[]| ->];unfold extended_kind;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(leaf_publishes_tag s t r nib nlen ptr len ret (proj1 Ms) H Ni Nl Ptr Len Run);reflexivity.
Qed.
End Qzbbb.

Module Qzbbc.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.
Import Qz92b Qz926 Qz92d Qz891.
Import asm.
Import Qzbbb Qz92e Qzbb0 Qzba4 Qzb48.
Theorem tracked_assigning_typed_path_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h dst vp vl arr n:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
row_buffer s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
exists r,has_word t dst r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M B Site (key & len & level & K & L & Lv & Bound & Buffer) P0 L0 Range V Room E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:has_word entry(strlit "vptr")vp /\has_word entry(strlit "vlen")vl)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(indexed_buffer_suffix s h key len(w2n level)Buffer Bound) as Suffix;rewrite n2w_w2n in Suffix.
rewrite <-(word_sub_w2n len level) in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(tracked_typed_path_leaf_result start entry z h (key+level)%w (len-level)%w vp vl v arr n M B At Suffix (proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt) Range V Room Leaf) as(r & -> & Ready).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End Qzbbc.

Module Qzbbd.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz92e Qz92b Qz923 Qz926.
Import Qz92f Qzbbc Qzbb4 Qzbb0 Qzba4 Qzb6d Qzb48 Qz936.
Lemma returned_field_snapshot {F}(s:state 64 F)h r:typed_returned_node s h r ->returned_node_fields s h r.
Proof.
intros(hp & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _) & Data & Ch).
exists live,kinds;auto.
Qed.
Lemma returned_fields_memory {F}(s t:state 64 F)h r:memory t=memory s ->returned_node_fields s h r ->returned_node_fields t h r.
Proof.
intros W(nodes & tags & Child & Graph & V & Cache & E);exists nodes,tags;split;[exact Child|split;[rewrite W;exact Graph|]].
split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold proper_index_edges in *;rewrite W;exact E]].
Qed.
Definition tracked_descriptor_source `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h arr count:=exists ptr len,has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")len /\indexed_value_range h ptr len /\tracked_indexed_descriptor_values s arr h count /\w2n arr+16*count<=w2n h.


Lemma tracked_descriptor_source_assign `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h arr count k v:k<>strlit "vptr" ->k<>strlit "vlen" ->tracked_descriptor_source s h arr count ->tracked_descriptor_source(set_var k v s)h arr count.
Proof. intros P L(ptr & len & A & B & R);exists ptr,len;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;tauto. Qed.


Definition tracked_typed_null_row_result `{pair_check : DescriptorPairCheck} {F}(t:state 64 F) h arr count:=exists r,has_word t(strlit "result")r /\(returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count) /\inactive(strlit "go")t.


Lemma tracked_typed_null_relink `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h arr count r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
(returned_node_fields s h r /\tracked_indexed_descriptor_values s arr h count) ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split.
{ destruct Ready as(Fields & V);split;[exact(returned_fields_memory en t h r(f_equal fst Obs) Fields)|].
unfold tracked_indexed_descriptor_values in *;assert(W:memory t=memory en)by exact(f_equal fst Obs);rewrite W;exact V. }
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.


Definition tracked_typed_null_row_step `{pair_check : DescriptorPairCheck} {F}(start:state 64 F) h arr count p:=forall s t,reached Qz15.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->row_buffer s h ->tracked_descriptor_source s h arr count ->
evaluate(p,s)=(None,t) ->tracked_typed_null_row_result t h arr count.


Lemma tracked_typed_null_row_decl `{pair_check : DescriptorPairCheck} {F}(start:state 64 F) h arr count k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "vptr" ->k<>strlit "vlen" ->
tracked_typed_null_row_step start h arr count p ->tracked_typed_null_row_step start h arr count(Dec k sh e p).
Proof.
intros N S G R K L V A B Next s t At Node Slot Own Source E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (row_buffer_assign _ _ _ v K L V Own) (tracked_descriptor_source_assign _ _ _ _ _ v A B Source) Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.


Theorem tracked_typed_null_indexed_row `{pair_check : DescriptorPairCheck} {F}(start:state 64 F) h arr count:mapped start ->base_addr start=n2w sourceBase ->tracked_typed_null_row_step start h arr count insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply tracked_typed_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own Source E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
assert(Ref:row_buffer en h) by(eapply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:tracked_descriptor_source en h arr count)by(unfold en;apply tracked_descriptor_source_assign;[discriminate|discriminate|exact Source]).
destruct Src as(ptr & len & Ptr & Len & Good & V & Room).
destruct(tracked_assigning_typed_path_leaf start en last h (strlit "r") ptr len arr count M B Leaf Ref Ptr Len Good V Room Choice)as(r & R & Typed & Vlast).
pose proof(conj(returned_field_snapshot last h r Typed)Vlast)as Ready.
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(tracked_typed_null_relink last t h arr count r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzbbd.

Module Qzbbe.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz92e Qz92f Qz926.
Import Qzbbd Qzbb4 Qzba4.
Lemma tracked_one_typed_insertion_row `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h arr count:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
row_buffer s h ->tracked_descriptor_source s h arr count ->evaluate(While descent_guard insert_row,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Own Source E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_null_indexed_row start h arr count M B (dec_clock s) u Site Nd Slot Own Source Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.


Theorem tracked_typed_empty_insertion `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->row_buffer s h ->tracked_descriptor_source s h arr count ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At Nd Own Source Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:row_buffer entry h) by(unfold entry;apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
assert(Src:tracked_descriptor_source entry h arr count)by(unfold entry;repeat(apply tracked_descriptor_source_assign;[discriminate|discriminate|]);exact Source).
destruct(tracked_one_typed_insertion_row start entry u h arr count M B Site N ltac:(reflexivity) ltac:(reflexivity) Buf Src Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qzbbe.

Module Qzbbf.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8.

Import Qz8eb.
Import Qz926 Qz925 Qz92a Qz931.
Import Qz92b Qz92e Qz929 Qz932 Qzbbe Qzbbd Qzbb4 Qzbb0 Qzb48 Qzba4.
Lemma tracked_typed_empty_insert_update `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->encoded_index_paths s h ->tracked_descriptor_source s h arr count ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own (vp & vl & P & L & Good & V & Room) E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P,L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:row_buffer entry h).
{ exists key,len,(n2w 0);unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
assert(Src:tracked_descriptor_source entry h arr count).
{ exists vp,vl;split;[|split;[|exact(conj Good(conj V Room))]];unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(tracked_typed_empty_insertion start entry z h arr count v M B Visit N Key Src Run)as(r & -> & Fields & Keep).
exists r;split;[|split;[|exact(conj Fields Keep)]];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.


Lemma tracked_typed_empty_delete_update `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->tracked_indexed_descriptor_values s arr h count ->
evaluate(setter_delete,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (path_code _ _ (proj1 M) _ _ Visit) N Run) as(-> & Mem & G).
exists(n2w 0);split;[|split];try solve[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity] || assumption || reflexivity].
split;[apply null_returned_node_fields|change(tracked_indexed_descriptor_values z arr h count);unfold tracked_indexed_descriptor_values;rewrite Mem;exact Own].
Qed.


Lemma tracked_typed_empty_path_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h arr count:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->
encoded_index_paths s h ->tracked_descriptor_source s h arr count ->evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B Site Handle Root Forest Src E.
pose proof(empty_path_arm start s t h M B Site Handle Root Forest E)as(q & Hw & Q & Tree).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached Qz15.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
assert(Fields:exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count).
{ destruct(negb _) eqn:Side.
- destruct Src as(ptr & len & _ & _ & _ & V & _);exact(tracked_typed_empty_delete_update start s t h arr count M B At Handle Root V E).
- exact(tracked_typed_empty_insert_update start s t h arr count M B At Handle Root Forest Src E). }
destruct Fields as(r & _ & R & Data & V);unfold has_word in R,Q;rewrite Q in R;injection R as <-.
exists q;exact(conj Hw(conj Q(conj(join_returned_node_fields t h q Tree Data)V))).
Qed.
End Qzbbf.

Module Qzbc0.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz907 Qza87 Qz3af.
Import Qz93a Qzaae Qza8f.
Import Qzbba Qzb6a Qzb48 Qzba4 Qzb6d Qz2ef.
Definition tracked_retained_typed_root `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds r kind arr count:=
exists next more ks,split_path_pool t h next more ks /\indexed_node_data t h more ks /\tracked_indexed_descriptor_values t arr h count /\more r /\ks r=kind /\
(forall n,live n ->more n /\ks n=kinds n) /\(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len).




Theorem tracked_tail_typed_extension `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds x y z nib len child arr count ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros args call M B At Pool Buf Valid X Y Z Data Descs RoomD E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(node_alloc_site_heap start entry (function_body guestFn_node_new_ext) M B eq_refl Site)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(trie_minimum_block(kinds hp));lia]. }
destruct(fresh_indexed_extension_data entry u h hp live kinds nib len child ret Me Heap (conj Lo Cap) Al Blocks Data Ne N Len Ch Run)as(_ & More).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])entry)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh entry u hp ret (proj1 Me) Heap Cap Sc Run)as Fresh.
pose proof(tracked_fresh_frames_descriptors entry u h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(split_allocated_extension start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
rewrite End;split;[exact R|exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold extended_kind;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
Qed.
End Qzbc0.

Module Qzbc1.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb48 Qzb6e Qz8e9 Qz3c6 Qz886 Qz706 Qz5ee.
Lemma invalidation_value_graph {F}(s t:state 64 F)(hp h killed:word64) live kinds:
code s=guest_table ->trie_blocks(w2n hp)live kinds ->live killed ->has_word s(strlit "node")killed ->
holds(trie_value_assertion h kinds live)(memory s) ->evaluate(invalidate_site,s)=(None,t) ->holds(trie_value_assertion h kinds live)(memory t).
Proof.
intros C Blocks In Node V E;apply(holds_local _ (memory s)(memory t));[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & Nn & -> & Room & Kind).
pose proof(proj1 Blocks n Nn)as Fn;pose proof(proj1 Blocks killed In)as Fk;pose proof(w2n_lt hp)as Dim.
assert(Sz:32<=trie_block_bytes(kinds killed))by(destruct(kinds killed);cbn[trie_block_bytes];lia).
apply(invalidation_record_field s t killed n (trie_block_bytes(kinds n)) off C Node E);try lia.
- destruct(decide(killed=n))as[Eq|D];[left;exact Eq|right;unfold disjoint_intervals;destruct(proj2 Blocks killed n In Nn D);lia].
Qed.
Lemma update_link_value_graph {F}(s t:state 64 F)(hp h addr:word64) live kinds:
trie_blocks(w2n hp)live kinds ->structural_cell kinds live addr ->
(forall a,a<>addr ->memory t a=memory s a) ->holds(trie_value_assertion h kinds live)(memory s) ->holds(trie_value_assertion h kinds live)(memory t).
Proof.
intros Blocks Link Frame V;apply(holds_local _ (memory s)(memory t));[|exact V].
intros a Cell;apply Frame;intro Eq;subst a;exact(graph_value_separation hp live kinds h Blocks addr Link Cell).
Qed.
End Qzbc1.

Module Qzbc2.
Import Qzbab.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz318 Qzd9 Qzbb6 Qz88f.
Import Parameters SourceSemantics.
Import alignment.
Import Qzbc1 Qzba4 Qz6a7.
Theorem tracked_write_indexed_child `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h (hp:word64) live kinds owner off child arr count:
trie_blocks(w2n hp)live kinds ->live owner ->32<=off ->off+8<=trie_block_bytes(kinds owner) ->
structural_cell kinds live(owner+n2w off)%w ->child<>owner ->
(forall a,memory t a=if decide(a=(owner+n2w off)%w) then Word child else memory s a) ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->
w2n arr+16*count<=w2n h ->w2n h<=w2n owner ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros Blocks I Lo B Link Ne W (V & Cache & E) Descs Size Low.
pose proof(w2n_lt hp)as Dim;pose proof(proj1 Blocks owner I)as Fo.
assert(Other:forall a,a<>(owner+n2w off)%w ->memory t a=memory s a)by(intros;rewrite W;destruct(decide _);congruence).
assert(Same:forall n k,live n ->k+8<=trie_block_bytes(kinds n) ->(n+n2w k)%w=(owner+n2w off)%w ->n=owner /\k=off).
{ intros n k J Bound Eq;pose proof(proj1 Blocks n J);apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia.
destruct(decide(n=owner))as[->|Away];[split;[reflexivity|lia]|destruct(proj2 Blocks n owner J I Away);lia]. }
split.
- split;[exact(update_link_value_graph s t hp h (owner+n2w off)%w live kinds Blocks Link Other V)|split].
+ intros n J;destruct(Cache n J)as(A & D & Bound);split;[exact A|split;[exact D|]];rewrite Other;[exact Bound|].
intro Eq;destruct(Same n 16 J ltac:(pose proof(trie_minimum_block(kinds n));lia) Eq);lia.
+ intros n J;specialize(E n J);destruct(kinds n)eqn:K;try exact E.
* rewrite W;destruct(decide _)as[Eq|_];[destruct(Same n 48 J ltac:(rewrite K;cbn;lia) Eq)as[-> _];exact Ne|exact E].
* intros i Small;unfold slot_at,Qz434.slot_address;rewrite W;destruct(decide _)as[Eq|_];[|exact(E i Small)].
destruct(Same n (32+i*8) J ltac:(rewrite K;change(32+i*8+8<=176);lia) Eq)as[-> _];exact Ne.
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Bound;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
intros j J;destruct(Descs j J)as(p & l & P & L & R);exists p,l;unfold tx_length_cell in *.
rewrite !Older by(rewrite frame_slot_offset;pose proof(w2n_lt h);lia);auto.
Qed.
End Qzbc2.

Module Qzbc3.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb48 Qzb6e Qz8e9 Qz3c6 Qz9c Qz3ed.
Lemma value_field_room kind off:trie_value_offset kind=Some off ->off+16<=trie_block_bytes kind.
Proof. destruct kind;intro K;try discriminate K;injection K as <-;cbn[trie_block_bytes];lia. Qed.
Theorem replace_indexed_value {F}(s u t:state 64 F)h (hp:word64) live kinds node off key vk lk ptr len:
trie_blocks(w2n hp)live kinds ->live node ->trie_value_offset(kinds node)=Some off ->
holds(trie_value_assertion h kinds live)(memory s) ->indexed_value_range h ptr len ->
has_word s key node ->has_word s vk ptr ->has_word s lk len ->
evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->
holds(trie_value_assertion h kinds live)(memory t).
Proof.
intros(Fit & Sep) In Kind V Range N P L A B.
destruct(header_store s u key node off (Var Local vk) ptr N P A)as(Lu & Gu & W1).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact N).
assert(Lu':has_word u lk len)by(unfold has_word;rewrite Lu;exact L).
destruct(header_store u t key node (off+8)(Var Local lk) len Nu Lu' B)as(_ & _ & W2).
intros m k Im Km;destruct(V m k Im Km)as(Pd & Ld & Old);split;[exact Pd|split;[exact Ld|]].
pose proof(Fit node In)as Fn;pose proof(Fit m Im)as Fm;pose proof(value_field_room _ _ Kind);pose proof(value_field_room _ _ Km);pose proof(w2n_lt hp).
destruct(decide(m=node))as[->|Ne].
- rewrite Kind in Km;injection Km as <-.
assert(D:(node+n2w off)%w<>(node+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
rewrite !W2;repeat destruct(decide _);try congruence;rewrite W1;destruct(decide _);[exact Range|contradiction].
- assert(Away:forall i j,i<=k+8 ->j<=off+8 ->(m+n2w i)%w<>(node+n2w j)%w).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;destruct(Sep m node Im In Ne);lia. }
assert(Keep:forall i,i<=k+8 ->memory t(m+n2w i)%w=memory s(m+n2w i)%w).
{ intros i Bound;rewrite W2;destruct(decide _)as[Eq|];[exfalso;exact(Away i (off+8) Bound ltac:(lia) Eq)|].
rewrite W1;destruct(decide _)as[Eq|];[exfalso;exact(Away i off Bound ltac:(lia) Eq)|reflexivity]. }
rewrite !Keep by lia;exact Old.
Qed.
End Qzbc3.

Module Qzbc4.
Import Qzbab.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz318 Qzd9 Qzbb6 Qz88f.
Import Parameters SourceSemantics.
Import alignment.
Import Qzbc3 Qz9c Qz3ed Qzba4 Qz6a7.
Lemma cache_value_separation (hp:word64) live kinds:
trie_blocks(w2n hp)live kinds ->forall n,live n ->~trie_value_cells kinds live(n+n2w 16)%w.
Proof.
intros(Fit & Sep) n I Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(m & k & J & Eq & Room & Bound).
pose proof(Fit n I);pose proof(Fit m J);pose proof(trie_minimum_block(kinds n));pose proof(w2n_lt hp).
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia.
destruct(decide(n=m))as[->|Ne];[destruct Bound as[[_ B]|[_ B]];lia|destruct(Sep n m I J Ne);lia].
Qed.
Theorem tracked_replace_indexed_node_data `{pair_check : DescriptorPairCheck} {F}(s u t:state 64 F)h (hp:word64) live kinds node off key vk lk ptr len arr count:
trie_blocks(w2n hp)live kinds ->live node ->trie_value_offset(kinds node)=Some off ->
indexed_node_data s h live kinds ->indexed_value_range h ptr len ->
has_word s key node ->has_word s vk ptr ->has_word s lk len ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n node ->
evaluate(panLang.Store(increment key(n2w off))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w(off+8)))(Var Local lk),u)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros Blocks I Kind (V & Cache & E) Range Node P L Descs Size Low A B.
pose proof(replace_indexed_value s u t h hp live kinds node off key vk lk ptr len Blocks I Kind V Range Node P L A B)as New.
destruct(header_store s u key node off (Var Local vk) ptr Node P A)as(Lu & _ & W1).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Lu':has_word u lk len)by(unfold has_word;rewrite Lu;exact L).
destruct(header_store u t key node (off+8)(Var Local lk) len Nu Lu' B)as(_ & _ & W2).
assert(W:forall a,~trie_value_cells kinds live a ->memory t a=memory s a).
{ intros a No;rewrite W2;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|].
rewrite W1;destruct(decide _)as[->|_];[exfalso;apply No;exists node,off;auto|reflexivity]. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a)by(intros a Cell;apply W;exact(graph_value_separation hp live kinds h Blocks a Cell)).
split.
- split;[exact New|split].
+ intros n In;destruct(Cache n In)as(Al & D & Sz);rewrite W;[auto|exact(cache_value_separation hp live kinds Blocks n In)].
+ intros n In;specialize(E n In);destruct(kinds n)eqn:K;try exact E.
* rewrite G;[exact E|exists n;split;[exact In|right;rewrite K;reflexivity]].
* intros i Lim;unfold slot_at;rewrite G;[exact(E i Lim)|exists n;split;[exact In|right;rewrite K;exists i;auto]].
- assert(Older:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Hi;pose proof(proj1 Blocks node I);pose proof(value_field_room _ _ Kind);pose proof(w2n_lt hp).
rewrite W2;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia|].
rewrite W1;destruct(decide _)as[Eq|_];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia|reflexivity]. }
intros j J;destruct(Descs j J)as(p & l & Pj & Lj & Good);exists p,l;unfold tx_length_cell in *.
rewrite !Older by(rewrite frame_slot_offset;pose proof(w2n_lt h);lia);auto.
Qed.
End Qzbc4.

Module Qzbc5.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qzbba Qzbb7 Qzbc2 Qzbc4 Qz9c Qzba4 Qzb48 Qzb6d Qzb6a Qz2ef.
Definition tracked_typed_attachment_post `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h hp live kinds br arr count:=exists next more ks,
split_path_pool t h next more ks /\indexed_node_data t h more ks /\tracked_indexed_descriptor_values t arr h count /\more br /\ks br=branch_block /\locals t=locals s /\
(forall n,live n ->more n /\ks n=kinds n) /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.


Theorem tracked_typed_terminal_post `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h hp live kinds br v vl ptr size arr count:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros Pool In Kind Br V L Data Range Descs Size Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:Qz3c6.writes_within(Qz937.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off [160;168] ->off+8<=trie_block_bytes(kinds br) /\(path_block(kinds br)->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(pool_node_change s t h hp live kinds br [160;168] _ Pool In Off Run G Post W) as(End & Keep).
destruct(tracked_replace_indexed_node_data s u t h hp live kinds br 160 (strlit "br") v vl ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity) Data Range Br V L Descs Size ltac:(specialize(Above br In);lia) A B)as(New & KeepD).
exists hp,live,kinds;split;[exact End|split;[exact New|split;[exact KeepD|]]];split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]].
Qed.


Theorem tracked_typed_attached_paths `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Data Range Descs Size Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(_ & _ & _ & H & _ & _ & Room & _ & _ & Above & _ & Blocks & _).
destruct(node_alloc_site_heap start en(function_body guestFn_node_new_leaf) M B eq_refl Enter)as(base & H0 & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in H0;rewrite H in H0;injection H0 as <-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_leaf_data en z h hp live kinds _ _ ptr size ret Me H (conj Lo Cap) Al ltac:(lia) Blocks Data Range Ni Ln Pt Sz Alloc)as(_ & More).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])en)by(intros name [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh en z hp ret (proj1 Me) H Cap Sc Alloc)as Fresh.
pose proof(tracked_fresh_frames_descriptors en z h hp arr count 64 ret Fresh Descs Size ltac:(lia))as Dz.
destruct(split_allocated_leaf start en z h hp live kinds _ _ ptr size ret M B Enter Pool (split_buffer_tail s h hp live kinds key len Nz Buf) Ni Ln Pt Sz Alloc) as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Keys:has_word after lf hp /\has_word after(strlit "br")br /\has_word after k key).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf) as ((Alt & _) & _);destruct Alt as [Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0) in Bytes.
destruct(small_nibble_index after key Bytes) as(i & I & Byte).
pose proof(split_slot_address after _ _ br key i N Key Byte) as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->extended_kind kinds hp leaf_block n=kinds n).
{ intros n Hn;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity];specialize(FitOld _ Hn);destruct(kinds hp);cbn in FitOld;lia. }
destruct(pool_branch_attachment after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) New (or_introl In) (eq_trans (Old br In) Kind) I (or_intror(or_intror eq_refl)) Addr Leaf Write) as(Post & Frame).
pose proof New as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks' & _).
pose proof(stored_word after u _ (Var Local lf) _ hp Addr Leaf Write)as(_ & Stored & Else).
assert(Cells:forall a,memory u a=if decide(a=Qz434.slot_address br i)then Word hp else memory after a)by(intros;destruct(decide _)as[->|Ne];[exact Stored|apply Else;exact Ne]).
pose proof(Old br In)as BrKind;rewrite Kind in BrKind.
destruct(tracked_write_indexed_child after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br (32+i*8) hp arr count Blocks' (or_introl In)
ltac:(lia) ltac:(rewrite BrKind;change(32+i*8+8<=176);lia)
ltac:(exists br;split;[left;exact In|right;rewrite BrKind;exists i;auto]) ltac:(intro Eq;subst br;specialize(FitOld hp In);rewrite Kind in FitOld;change(w2n hp+176<=w2n hp)in FitOld;lia)
Cells More Dz Size ltac:(specialize(Above br In);lia))as(Final & Dend).
exists (heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
split;[exact Post|split;[exact Final|split;[exact Dend|]]];split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]].
- destruct(store_keeps_bindings _ _ _ _ Write) as(Loc & _);unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold after;cbn [set_var set_locals locals];apply restore_single.
- split;[intros n Hn;split;[left|apply Old];exact Hn|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.


Theorem tracked_typed_split_step `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->split_buffer s h hp live kinds key len ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_step lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Data Range Descs Size Run.
pose proof(branch_guard s l len (n2w 0) L) as G;unfold split_step in At,Run.
destruct(bool_decide(len=n2w 0)) eqn:Z.
- rewrite(take_true _ _ _ _ G) in Run;exact(tracked_typed_terminal_post s t h hp live kinds br v vl ptr size arr count Pool In Kind Br V VL Data Range Descs Size Run).
- rewrite(take_false _ _ _ _ G) in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G)) as Side.
eapply(tracked_typed_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size arr count);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
Qed.
End Qzbc5.

Module Qzbc6.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qzbc5 Qzb48 Qzb6d Qzbba Qzbb7 Qzba4 Qz2ef.
Definition typed_split_input {F}(s:state 64 F) h hp live kinds k l v vl:=exists key len ptr size,
has_word s k key /\has_word s l len /\has_word s v ptr /\has_word s vl size /\split_buffer s h hp live kinds key len /\indexed_value_range h ptr size.
Lemma tracked_typed_named_step `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds br lf k l v vl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->typed_split_input s h hp live kinds k l v vl ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_step lf k l v vl,s)=(None,t) ->tracked_typed_attachment_post s t h hp live kinds br arr count.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf & Range) Data Desc Size Run.
exact(tracked_typed_split_step start s t h hp live kinds br lf k l v vl key len ptr size arr count M B Site P In Kind Br K L V VL FB FK Buf Data Range Desc Size Run).
Qed.


Lemma transport_typed_split_input {F}(s t:state 64 F) h hp live kinds next more ks k l v vl:
typed_split_input s h hp live kinds k l v vl ->
(forall name w,List.In name [k;l;v;vl] ->has_word s name w ->has_word t name w) ->
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len) ->
typed_split_input t h next more ks k l v vl.
Proof.
intros(key & len & ptr & size & K & L & V & VL & Buf & Range) Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|exact(conj(Keep key len Buf)Range)]]]].
Qed.
Theorem tracked_two_leaf_typed_paths `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
typed_split_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
typed_split_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\exists next more ks,split_path_pool t h next more ks /\indexed_node_data t h more ks /\tracked_indexed_descriptor_values t arr h count /\more hp /\ks hp=branch_block /\
(forall n,live n ->more n /\ks n=kinds n) /\forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len.
Proof.
intros M B At Pool First Second Data Descs Size Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(node_alloc_site_heap start en(function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(fresh_indexed_branch_data en z h hp live kinds val Me Heap (conj Lo Cap) Al Blocks Data Alloc)as(_ & NewData).
pose proof(branch_fresh en z hp val(proj1 Me) Heap Cap Al Alloc)as Fresh.
pose proof(tracked_fresh_frames_descriptors en z h hp arr count 176 val Fresh Descs Size ltac:(lia))as Dz.
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached Qz15.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
assert(R:live0 hp) by(right;reflexivity).
assert(T:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(F1:typed_split_input entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply transport_typed_split_input;[exact First| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:typed_split_input entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_typed_split_input;[exact Second| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(tracked_typed_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ arr count M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 NewData Dz Size A) as(h1 & live1 & ks1 & P1 & Data1 & Desc1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:typed_split_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_typed_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
destruct(tracked_typed_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ arr count M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 Data1 Desc1 Size B2) as(h2 & live2 & ks2 & P2 & Data2 & Desc2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact Data2|split;[exact Desc2|]]];split;[exact R2|split;[exact T2|split]]].
- intros n H;destruct(Old1 n(or_introl H)) as(I & K);destruct(Old2 n I) as(J & L);split;[exact J|rewrite L,K].
unfold ks0,extended_kind;destruct(decide _) as[->|];[|reflexivity].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (Fit & _) & _);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len (Keep1 key len (Keep key len Buf))).
Qed.
End Qzbc6.

Module Qzbc7.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz93f Qz909 Qz908 Qz2c0.
Import Qz940 Qza8f.
Import Qz907 Qzaec Qz3af Qz3d4 Qzbc0 Qzbc6 Qzbba Qzb48 Qzb6d Qzba4.
Theorem tracked_typed_leaf_split_end `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds nib pl child arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Buf Valid X Y Z Data Descs Room E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=child \/r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exists child,(kinds child);split;[reflexivity|split;[left;reflexivity|]];exists hp,live,kinds;split;[exact Pool|split;[exact Data|split;[exact Descs|split;[exact Valid|auto 6]]]]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
destruct(tracked_tail_typed_extension start s t h hp live kinds _ _ _ nib pl child arr count ret M B Side Pool Buf(or_intror Valid)X Y Z Data Descs Room Tail)as(R & P);exists hp,extension_block;exact(conj R(conj(or_intror eq_refl)P)).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.


Theorem tracked_typed_leaf_split_binding `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size node arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
live node ->kinds node=leaf_block ->has_word s(strlit "node")node ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 In Kind Node Data Range Desc Room E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
assert(LoadedValue:forall off val,eval s(panLang.Load One(increment(strlit "node")(n2w off)))=Some(ValWord val) ->val=theWord(memory s(node+n2w off)%w)).
{ intros off word Read;destruct(memory s(node+n2w off)%w)as[w]eqn:Cell;pose proof(node_field_value s node off w (ValWord word) Node Cell Read)as Eq;injection Eq as <-;reflexivity. }
pose proof(LoadedValue 48 oldp P)as OldP;pose proof(LoadedValue 56 oldsz Sz)as OldL.
assert(OldRange:indexed_value_range h oldp oldsz).
{ rewrite OldP,OldL;exact(proj2(proj2(proj1 Data node 48 In ltac:(rewrite Kind;reflexivity)))). }
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:typed_split_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(split_buffer_suffix s h hp live kinds ek el pl Old B1)OldRange)]]]]. }
assert(F2:typed_split_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(conj(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)Range)]]]]. }
destruct(tracked_two_leaf_typed_paths start en z h hp live kinds arr count val M B Enter Pool F1 F2 Data Desc Room Run) as(-> & next & more & ks & Post & MoreData & MoreDesc & Live & ChildKind & Grow & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
destruct(tracked_typed_leaf_split_end start after u h next more ks ek pl hp arr count ret M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) Live X Y Z MoreData MoreDesc Room End)as(r & k & R & Age & nh & final & tags & Pf & Df & Vf & Member & Kr & Grow2 & Keep2).
assert(Bound:w2n hp<=w2n r)by(destruct Age as[->| ->];[lia|destruct Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks hp Live);lia]).
exists r,k;split;[exact R|split;[exact Bound|]];exists nh,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split]].
- intros n Member0;destruct(Grow n Member0)as(V1 & K1);destruct(Grow2 n V1)as(V2 & K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End Qzbc7.

Module Qzbc8.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque guestAst evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz926 Qz937.
Import Qzaef Qza8f Qz936.
Import Qzbc4 Qzbc0 Qzba4 Qzb6d Qzb48 Qz8ed.
Lemma tracked_indexed_memory_frame `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h live kinds arr count:memory t=memory s ->indexed_node_data s h live kinds ->
tracked_indexed_descriptor_values s arr h count ->indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros W(V & Cache & E) D;split;[split;[rewrite W;exact V|split;[rewrite W;exact Cache|unfold proper_index_edges in *;rewrite W;exact E]]|unfold tracked_indexed_descriptor_values;rewrite W;exact D].
Qed.


Theorem tracked_returning_leaf_types `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h (hp:word64) live kinds n ptr len arr count ret:
code s=guest_table ->has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
trie_blocks(w2n hp)live kinds ->live n ->kinds n=leaf_block ->indexed_node_data s h live kinds ->
indexed_value_range h ptr len ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->w2n h<=w2n n ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros C Nd P L Blocks In Kind Data Range Descs Room Low Run;apply returned_if_yes in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Gz:memory entry=memory s) by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(tracked_indexed_memory_frame s entry h live kinds arr count Gz Data Descs)as(De & Ve).
unfold replace_leaf_payload in Tail.
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q entry u ret eq_refl Tail)as(m & A & Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q m u ret eq_refl Rest)as(fin & B & End)end.
apply return_state in End;subst u.
exact(tracked_replace_indexed_node_data entry m fin h hp live kinds n 48 (strlit "node")(strlit "vptr")(strlit "vlen") ptr len arr count Blocks In ltac:(rewrite Kind;reflexivity) De Range (V (strlit "node") n ltac:(discriminate) Nd)(V (strlit "vptr") ptr ltac:(discriminate) P)(V (strlit "vlen") len ltac:(discriminate) L) Ve Room Low A B).
Qed.


Theorem tracked_typed_matched_leaf `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F) h hp live kinds n ptr len arr count ret:
code s=guest_table ->split_path_pool s h hp live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
indexed_node_data s h live kinds ->indexed_value_range h ptr len ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\tracked_retained_typed_root s t h hp live kinds n leaf_block arr count.
Proof.
intros C Pool In K Nd P L Data Range Descs Room E;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz91d.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz3c6.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(pool_node_change_with_result s t h hp live kinds n [48;56] leaf_probe _ Pool In Offs E G Post W)as(Pt & Keep).
destruct(tracked_returning_leaf_types s t h hp live kinds n ptr len arr count ret C Nd P L Blocks In K Data Range Descs Room ltac:(specialize(Above n In);lia) E)as(New & Ds).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact New|split;[exact Ds|]]];split;[exact In|split;[exact K|auto]]].
Qed.
End Qzbc8.

Module Qzbc9.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qzaee Qzaf0 Qza8f.
Import Qzbc7 Qzbc0 Qzbc8 Qzba4 Qzb6d Qzb48.
Theorem tracked_typed_leaf_prefix `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size node arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
live node ->kinds node=leaf_block ->has_word s(strlit "node")node ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Live Knd Node Data Range Descs Room E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Qz2fa.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
assert(Params:has_word after(strlit "ek")ek /\has_word after(strlit "el")el /\has_word after(strlit "rk")rk /\has_word after(strlit "rl")rl /\has_word after(strlit "pl")pl /\has_word after(strlit "vptr")ptr /\has_word after(strlit "vlen")size)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X & Y & U & V0 & Z & P0 & L0).
assert(Nd:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(tracked_indexed_memory_frame s after h live kinds arr count(f_equal fst Obs) Data Descs)as(Da & Va).
destruct(tracked_typed_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size node arr count ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 Live Knd Nd Da Range Va Room End)as(r & kind & R & Age & nh & more & ks & Pf & Df & Vf & In & Kind & Grow & Keep).
exists r,kind;split;[exact R|split;[exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]].
Qed.


Theorem tracked_insert_typed_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r k arr count.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Data Range Descs Room E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached Qz15.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;destruct(tracked_typed_matched_leaf en mid h hp live kinds node ptr size arr count ret C Pool In Kind Nd P Ln Data Range Descs Room Probe)as(R & New);exact(conj R(conj(or_introl eq_refl)New)).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Args:has_word mid(strlit "ek")ek /\has_word mid(strlit "el")el /\has_word mid(strlit "rk")rk /\has_word mid(strlit "rl")rl /\has_word mid(strlit "vptr")ptr /\has_word mid(strlit "vlen")size)by(unfold has_word;rewrite Loc;auto 7).
destruct Args as(X1 & Y1 & X2 & Y2 & V1 & V2).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite Loc;exact Nd).
destruct(tracked_indexed_memory_frame en mid h live kinds arr count Mem Data Descs)as(Dm & Vm).
destruct(tracked_typed_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size node arr count ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 In Kind Nm Dm Range Vm Room Run)as(r & tag & R & Age & nh & more & ks & Pf & Df & Vf & Member & Kr & Grow & Keep).
exists r,tag;split;[exact R|split;[right;exact Age|]];exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]].
Qed.
End Qzbc9.

Module Qzbca.
Import Qzbab.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qzb9d Qzb6d Qzb6a Qzb48 Qzb6e Qz8e9 Qz8ea Qz3c6 Qz434 Qz44f Qz936 Qz1a0.
Import Qz318 Qzd9 Qzbb6 Qz88f.
Import Parameters SourceSemantics.
Import alignment.
Import Qzbc1 Qz886 Qz730 Qz706 Qz5ee Qzba4 Qz6a7.
Theorem invalidate_indexed_node {F}(s t:state 64 F)h (hp:word64) live kinds node:
code s=guest_table ->trie_blocks(w2n hp)live kinds ->live node ->has_word s(strlit "node")node ->
indexed_node_data s h live kinds ->evaluate(invalidate_site,s)=(None,t) ->indexed_node_data t h live kinds.
Proof.
intros C Blocks In N (Val & Cache & Edges) Run;split;[exact(invalidation_value_graph s t hp h node live kinds C Blocks In N Val Run)|].
split.
- intros n I;destruct(Cache n I)as(A & D & Len);split;[exact A|split;[exact D|]].
rewrite(proj2(invalidate_call_words s t node C N Run));destruct(decide _);[vm_compute;discriminate|exact Len].
- assert(W:forall n off,live n ->32<=off ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Lo Hi;pose proof(proj1 Blocks node In);pose proof(proj1 Blocks n I);pose proof(trie_minimum_block(kinds node));pose proof(w2n_lt hp).
apply(invalidation_record_field s t node n (trie_block_bytes(kinds n)) off C N Run);try lia.
destruct(decide(node=n))as[Eq|Ne];[left;exact Eq|right;unfold disjoint_intervals;destruct(proj2 Blocks node n In I Ne);lia]. }
intros n I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+ rewrite W;[exact Edges|exact I|lia|rewrite K;cbn;lia].
+ intros i B;unfold slot_at,Qz434.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem tracked_invalidate_older_descriptors `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h arr count node:
code s=guest_table ->has_word s(strlit "node")node ->tracked_indexed_descriptor_values s arr h count ->
w2n arr+16*count<=w2n h ->w2n h<=w2n node ->w2n node+32<dimword 64 ->
evaluate(invalidate_site,s)=(None,t) ->tracked_indexed_descriptor_values t arr h count.
Proof.
intros C N V Room Above Cap Run;destruct(invalidate_footprint s t node C N Run)as(_ & Away).
assert(W:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
intros j J;destruct(V j J)as(ptr & len & P & L & Good);exists ptr,len;unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;lia);auto.
Qed.
End Qzbca.

Module Qzbcb.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz2f7 Qz8c1 Qz2fc Qz937.
Import Qzaf1 Qza8f Qz94a.
Import Qzbc9 Qzbca Qzbc0 Qzba4 Qzb6d Qzb48 Qzb6a.
Lemma tracked_assign_typed_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size arr count:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,has_word t dst r /\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply assigned_call_clock;exact E]]]. }
unfold args in Args;cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "node"))) with(FLOOKUP(locals s)(strlit "node")) in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(function_body guestFn__insert_into_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
destruct(tracked_insert_typed_leaf start en z h hp live kinds node rk rl ptr size arr count v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Data Range Descs Room Run) as(r & tag & -> & Age & Post).
exists r,tag;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Age Post)].
Qed.


Theorem tracked_typed_leaf_dispatch `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_choice,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Data Range Descs Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 1) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test)) as Call.
assert(Args:leaf_row_keys u key len level ptr size).
{ unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(trie_minimum_block(kinds node))as Minimum;pose proof(w2n_lt hp)as Limit.
pose proof(tracked_invalidate_older_descriptors en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia) ltac:(lia) W)as Vu.
destruct(tracked_assign_typed_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size arr count M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Du Range Vu Room Choice) as(r & tag & R & Age & nh & more & ks & Pf & Df & Vf & Member & KindR & Grow & Bf).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[exact Age|split]].
{ exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]. }
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qzbcb.

Module Qzbcc.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.
Import Qz94b.
Import Qzbcb Qzbc0 Qzbbd Qzbb4 Qzba4 Qzb6d Qzb48.
Theorem tracked_typed_leaf_root_row `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_row,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) Data Range Descs Room E.
unfold insert_row,outer_step in At,E;cbn [first_loop function_body guestFn__mpt_insert_node body] in At,E.
do 4 (let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & _ & Next & Body & ->);clear At E;rename Next into At;rename Body into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(vr & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "slot")(n2w 0) /\leaf_row_keys en key len level ptr size).
{ unfold en,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd & Slot & Keys).
destruct(tracked_typed_leaf_dispatch start en last h hp live kinds node key len level ptr size arr count M B ChoSite Pool In Kind Nz Nd Buf Keys Data Range Descs Room Choice)as(r & tag & R & _ & (next & more & ks & Pnew & Dnew & Vnew & Member & _) & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
assert(Ready:returned_node_fields last h r /\tracked_indexed_descriptor_values last arr h count)by(split;[apply returned_field_snapshot;exists next,more,ks;exact(conj Pnew(conj Dnew(or_intror Member)))|exact Vnew]).
destruct(tracked_typed_null_relink last _ h arr count r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Ready (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.


Lemma tracked_one_typed_leaf_row `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count:mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While descent_guard insert_row,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start (dec_clock s) u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.


Theorem tracked_typed_leaf_root_insertion `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\returned_node_fields t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Data Range Descs Room Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len level ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(tracked_one_typed_leaf_row start entry u h hp live kinds node key len level ptr size arr count M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Data Range Descs Room Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qzbcc.

Module Qzbcd.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb9c Qz923 Qz8e9 Qzb48 Qzb6a Qz91e Qz8af Qz3c6 Qz44f Qz91d Qz8eb.
Import Qzbb0 Qz926.
Import Qz92b Qz925 Qz921 Qz936 Qzb6d Qzb9d.
Theorem buffered_typed_root {F}(s:state 64 F)h root:
encoded_index_paths s h ->typed_root_handle s h ->memory s h=Word root ->
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
split_path_pool s h hp live kinds /\(indexed_node_data s h live kinds /\live_child live root) /\split_buffer s h hp live kinds key len.
Proof.
intros Enc (hp1 & r1 & nodes & tags & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TypedGraph & _) & (Value & Cache & Edges) & Cell1 & Vr) Cell.
destruct(encoded_index_buffer s h Enc)as(key & len & Pair & hp & out & dst & r & sec & live & kinds & (Hp & Out & Dst & Room & Low & Dlow & High & (Cr & Sec) & Blocks & Graph & Valid & Paths & Height) & (Slice & Away) & Upper).
rewrite Cell in Cr,Cell1;injection Cr as <-;injection Cell1 as <-;clear Cell.
set(both:=fun n=>live n /\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n (A & B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(trie_graph_assertion kinds both)(memory s)).
{ intros n I;destruct I as(A & B);destruct(Graph n A)as(Tag & L);destruct(TypedGraph n B)as(_ & R).
split;[exact Tag|];rewrite <-(K n(conj A B))in R;unfold stored_edges in *;destruct(kinds n);try exact Logic.I.
- apply shared_child;assumption.
- intros i LT;apply shared_child;auto. }
exists key,len,hp,both,kinds;split;[exact Pair|split;[|split]].
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+ intros n I;apply High, I.
+ split;[exact Sec|split].
* split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
* split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(pk & pl & Ptr & Len & V & Apart).
exists pk,pl;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c & C & Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split.
+ split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
* intros n I;exact(Cache n(proj2 I)).
* intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
+ exact(shared_child live nodes root Valid Vr).
- split;[split;[exact Slice|]|exact Upper].
intros a Cell(n & I & Bound);apply(Away a Cell);exists n;exact(conj(proj1 I)Bound).
Qed.
End Qzbcd.

Module Qzbce.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8de.
Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import Qz923 Qz925 Qz91d Qz91e.

Import Qza5e Qza5d Qza5a Qza59 Qza54 Qza02 Qz432.
Import Qza5f Qza7a Qz7ca.
Import Qzbaf Qzb9c Qzb9d Qzbb0 Qzbb2 Qzbb3 Qzb48 Qzba4 Qz936 Qzb6d Qz8b4.
Local Opaque guestAst guest_table evaluate.
Lemma structural_typed_handle {F}(s:state 64 F) h:typed_root_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
End Qzbce.

Module Qzbcf.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee.
Import Qz949 Qz938 Qz86b Qz112 Qz2f7 Qz8c1 Qz2fc Qz937.
Import Qza75 Qza63 Qza02 Qz94a.
Import Qzad8 Qz434 Qz2fb Qz706.
Import Qz90c Qza2 Qzb1 Qzbc8 Qzbc4 Qzbca Qzb6d Qzb6a Qzb48 Qzba4 Qzad7.
Lemma tracked_typed_branch_choice `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds node key len level ptr size arr count:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->has_word s(strlit "node")node ->
leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_branch,s)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros C Pool In Kind N(K & Len & Lv & P & V) Data Range Desc Room E.
let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t))in E.
pose proof(compare_locals s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(take_true _ _ _ _ G)in E;destruct(seq_done _ _ _ _ E)as(u & A & Tail);destruct(seq_done _ _ _ _ Tail)as(z & B & Save).
destruct Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
destruct(assignment_state _ _ _ _ Save)as(x & _ & ->).
exact(tracked_replace_indexed_node_data s u z h hp live kinds node 160 (strlit "node")(strlit "vptr")(strlit "vlen")ptr size arr count Blocks In ltac:(rewrite Kind;reflexivity)Data Range N P V Desc Room ltac:(specialize(Above node In);lia) A B).
- rewrite(take_false _ _ _ _ G)in E;change(evaluate(branch_index_arm,s)=(None,t))in E.
pose proof(read_only_sound no_reads (@no_reads_sound F) branch_index_arm eq_refl s t None C E)as Obs.
exact(tracked_indexed_memory_frame s t h live kinds arr count(f_equal fst Obs) Data Desc).
Qed.


Theorem framed_tracked_typed_branch_dispatch (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:
mapped start ->reached Qz15.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_choice,s)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table Data Range Descs Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 3) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 3)) by reflexivity.
destruct(reject_hash_normal en x (n2w 3) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 3)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 3)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Fit;pose proof(trie_minimum_block(kinds node))as Min;pose proof(w2n_lt hp)as Lim.
pose proof(tracked_invalidate_older_descriptors en u h arr count node C Ne Descs Room ltac:(specialize(Above node In);lia) ltac:(lia) W)as Vu.
exact(tracked_typed_branch_choice u z h hp live kinds node key len level ptr size arr count Cu Post In Kind Nu Args Du Range Vu Room Choice).
Qed.
End Qzbcf.

Module Qzbd0.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzbcf Qzbc8 Qzb48 Qzba4 Qzb6d.
Theorem framed_tracked_typed_root_branch_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_row,s)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table Data Range Descs Room E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_stored_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
assert(Zero:has_word z(strlit "slot")(n2w 0)).
{ unfold has_word;rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I);unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _ (proj1 M) _ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(root_insert_tail_frame z fin node C Zero R Tail)as(Res & Mem & Gl & Select).
destruct((framed_tracked_typed_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Descs Room Choice)as(Dz & Vz).
exact(tracked_indexed_memory_frame z fin h live kinds arr count Mem Dz Vz).
Qed.
End Qzbd0.

Module Qzbd1.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qzadc Qzada Qz2f8 Qz702 Qz704 Qza1 Qza2.
Import Qzbc2 Qzb6d Qzba4 Qzae6 Qzb6a.
Definition parent_slot_kind(k:trie_block_kind)(parent slot:word64):=
(k=extension_block /\slot=(parent+n2w 48)%w) \/(k=branch_block /\exists i,i<16 /\slot=Qz434.slot_address parent i).
Theorem framed_tracked_typed_interior_tail (track:bool) `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr parent slot r arr count:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
live parent ->parent_slot_kind(kinds parent) parent slot ->live_child live r ->r<>parent ->
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->indexed_node_data s h live kinds ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_tail,s)=(None,t) ->
split_path_pool t h hp live kinds /\indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count /\(index_table_frame track) t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall root,has_word s(strlit "result")root ->has_word t(strlit "result")root) /\memory t slot=Word r /\
forall next child,has_word s(strlit "next_slot")next ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")next /\has_word t(strlit "node")child.
Proof.
intros C P T Low In Link Child Ne Sl R Data Descs Size E.
assert(Slot:indexed_child_slot live kinds slot)by(exists parent;exact(conj In Link)).
destruct((framed_stored_interior_tail track) s t h hp live kinds hdr slot r C P T Low Slot Child Sl R E)as(Pt & Tt & Buf & Res & Cell & Away & Next).
assert(W:forall a,memory t a=if decide(a=slot)then Word r else memory s a)by(intros;destruct(decide _)as[->|D];[exact Cell|exact(Away _ D)]).
destruct P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
assert(Off:exists off,slot=(parent+n2w off)%w /\32<=off /\off+8<=trie_block_bytes(kinds parent)).
{ destruct Link as[(K & ->)|(K & i & L & ->)];[exists 48;split;[reflexivity|rewrite K;change(32<=48 /\48+8<=56);lia]|exists(32+i*8);split;[reflexivity|rewrite K;change(32<=32+i*8 /\32+i*8+8<=176);lia]]. }
destruct Off as(off & Eq & Lo & Hi);assert(S:structural_cell kinds live slot).
{ exists parent;split;[exact In|right];destruct Link as[(K & L)|(K & i & Lim & L)];rewrite K;[exact L|exists i;auto]. }
rewrite Eq in S,W.
destruct(tracked_write_indexed_child s t h hp live kinds parent off r arr count Blocks In Lo Hi S Ne W Data Descs Size ltac:(specialize(Above parent In);lia))as(Dt & Vt).
exact(conj Pt(conj Dt(conj Vt(conj Tt(conj Buf(conj Res(conj Cell Next))))))).
Qed.
End Qzbd1.

Module Qzbd2.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qz44f Qzbd1 Qzbcf Qzb6d Qzb48 Qzba4 Qzae8.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->
parent_slot_kind(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_ & _ & E) In [(K & ->)|(K & i & B & ->)] Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold slot_at in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:
mapped start ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")oldslot ->has_word s(strlit "result")root ->indexed_child_slot live kinds oldslot ->memory s oldslot=Word node ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_row,s)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_stored_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
destruct((framed_tracked_typed_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr arr count M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as(Dz & Vz).
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & Ip & Link).
pose proof(loaded_child_apart s h live kinds parent oldslot node Data Ip Link Old)as Ne.
destruct((framed_tracked_typed_interior_tail track) z fin h hp live kinds hdr parent oldslot node arr count C Pz Tz Low Ip Link (or_intror In)Ne(proj1 Sz)R Dz Vz Room Tail)as(_ & Df & Vf & _).
exact(conj Df Vf).
Qed.
End Qzbd2.

Module Qzbd3.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.
Import Qz92b Qz926 Qz92d Qz891.
Import asm.
Import Qz92e Qz8e9 Qza87 Qza8f Qz940 Qz93a Qz936 Qza02.
Import Qzbba Qzb6d Qzb48 Qzba4 Qzbc0 Qz2ef.
Theorem framed_tracked_assigning_typed_index_leaf (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds hdr key len level dst p l arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->has_word s(strlit "vptr")p ->has_word s(strlit "vlen")l ->indexed_value_range h p l ->indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
has_word t dst hp /\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
rewrite Pt0,Vl0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord p;ValWord l]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(P2:has_word entry(strlit "vptr")p /\has_word entry(strlit "vlen")l)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct P2 as(Pt & Vl).
pose proof(split_buffer_suffix s h hp live kinds key len level Buffer Bound)as Suffix.
destruct((framed_returning_leaf_constructor track) start entry z h hp live kinds hdr (key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R & _ & Tab & _).
destruct(split_allocated_leaf start entry z h hp live kinds (key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & Pz & Bz).
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Fit & _ & _ & _ & _ & Blocks & _).
destruct(node_alloc_site_heap start entry(function_body guestFn_node_new_leaf) M B eq_refl At)as(base & PH & Lo & Cap & Al).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in PH;rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(fresh_indexed_leaf_data entry z h hp live kinds _ _ p l v Me Heap (conj Lo Cap) Al ltac:(lia) Blocks Data Range (proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & New).
assert(SC:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])entry)by(intros name Hit;destruct(Sc name Hit)as(w & Val);eexists;exact Val).
pose proof(leaf_fresh entry z hp v(proj1 Me) Heap Cap SC Leaf)as Fresh.
pose proof(tracked_fresh_frames_descriptors entry z h hp arr count 64 v Fresh Descs Room ltac:(lia))as Dz.
subst v;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[|exact Tab]].
exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
split;[exact Pz|split;[exact New|split;[exact Dz|split;[right;reflexivity|split]]]].
- unfold extended_kind;destruct(decide _);congruence.
- split;[|exact Bz];intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);destruct(kinds hp);cbn[trie_block_bytes]in *;lia|reflexivity]].
Qed.
End Qzbd3.

Module Qzbd4.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaea Qza8f Qz92e Qz926.
Import Qzbb0 Qzbd1 Qzbd3 Qzbc0 Qzba4 Qzb6d Qzb48 Qzb6a Qzbbd Qzbb4.
Theorem framed_tracked_typed_interior_null_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\typed_returned_node t h root /\tracked_indexed_descriptor_values t arr h count /\(index_table_frame track) t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table Data Range Descs Room E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _ (n2w 0)(n2w 0)Nd)as Test;rewrite(take_true _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K & Len & Lv & V & VL).
destruct((framed_tracked_assigning_typed_index_leaf track) start en z h hp live kinds hdr key len level(strlit "r") ptr size arr count M Base Leaf Pool Buf Low Table K Len Lv Bound V VL Range Data Descs Room Choice)as(R & (nh & more & ks & Pz & Dz & Vz & Fresh & _ & Grow & _) & Tz).
assert(Kept:forall k w,framed k (panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")null_leaf_args)=true ->has_word en k w ->has_word z k w).
{ intros k w Fr H;unfold has_word;rewrite(framed_sound k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & ParentIn & Cases).
assert(Link:parent_slot_kind(ks parent)parent slot)by(unfold parent_slot_kind;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>parent)by(intro Eq;subst parent;pose proof(proj1 Blocks hp ParentIn);pose proof(trie_minimum_block(kinds hp));lia).
destruct((framed_tracked_typed_interior_tail track) z fin h nh more ks hdr parent slot hp arr count C Pz Tz Low (proj1(Grow parent ParentIn)) Link (or_intror Fresh) Ne Sl R Dz Vz Room Tail)as(Pf & Df & Vf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qzbd4.

Module Qzbd5.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaea Qza8f Qz92e Qz926.
Import Qzaeb Qzaf2 Qza76 Qz940.
Import Qzbd1 Qzbcb Qzbc0 Qzba4 Qzb6d Qzb48 Qzb6a Qzbb0.
Theorem framed_tracked_typed_interior_leaf_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\typed_returned_node t h root /\tracked_indexed_descriptor_values t arr h count /\(index_table_frame track) t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table Data Range Desc Room E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(split_buffer_suffix s h hp live kinds key len level Buf Bound)as Suffix.
destruct(tracked_typed_leaf_dispatch start en z h hp live kinds node key len level ptr size arr count M Base Site Pool Member Kind Nz Nd Suffix Args Data Range Desc Room Choice)as(r & tag & R & Age & (nh & more & ks & Pz & Dz & Vz & Fresh & _ & Grow & _) & Loc).
pose proof((framed_stored_leaf_dispatch_table track) start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct Parent as(parent & ParentIn & Cases).
assert(Link:parent_slot_kind(ks parent)parent slot)by(unfold parent_slot_kind;rewrite(proj2(Grow parent ParentIn));exact Cases).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:r<>parent).
{ intro Eq;subst parent;destruct Age as[->|Age].
- destruct Cases as[(Bad & _)|(Bad & _)];congruence.
- pose proof(proj1 Blocks r ParentIn);pose proof(trie_minimum_block(kinds r));lia. }
destruct((framed_tracked_typed_interior_tail track) z fin h nh more ks hdr parent slot r arr count C Pz Tz Low(proj1(Grow parent ParentIn)) Link (or_intror Fresh)Ne Sl R Dz Vz Room Tail)as(Pf & Df & Vf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror(proj1(Grow root In)))))|exact(conj Vf Tf)]]].
Qed.
End Qzbd5.

Module Qzbd6.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaea Qza8f Qz92e Qz926.
Import Qzaeb Qzaf2 Qza76 Qz940.
Import Qzaf3 Qzae8 Qzb23 Qz945 Qzaaa.
Import Qzbd0 Qzbd2 Qzbd4 Qzbd5 Qzb24 Qzadb Qzaf4 Qzbb0 Qzba4 Qzb6d Qzb48.
Definition framed_tracked_typed_insert_exit (track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F) h hdr arr count:=exists r,has_word s(strlit "go")(n2w 0) /\has_word s(strlit "result")r /\typed_returned_node s h r /\tracked_indexed_descriptor_values s arr h count /\(index_table_frame track) s hdr.





Definition framed_tracked_typed_row_outcome (track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:=
(framed_tracked_typed_insert_exit track) s h hdr arr count \/((framed_indexed_insert_next track) s h hp live kinds hdr key len /\indexed_node_data s h live kinds /\tracked_indexed_descriptor_values s arr h count).





Definition framed_tracked_typed_extension_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,
reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->
insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_row,s)=(None,t) ->(framed_tracked_typed_row_outcome track) t h hp live kinds hdr key len arr count.





Theorem framed_tracked_typed_branch_outcome (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->
(slot=n2w 0 \/(live root /\indexed_child_slot live kinds slot /\memory s slot=Word node)) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_row,s)=(None,t) ->(framed_tracked_typed_row_outcome track) t h hp live kinds hdr key len arr count.
Proof.
intros M At Pool In Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E.
assert(Result:exists pub,live pub /\split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "result")pub /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")slot /\has_word t(strlit "node")child /\live_child live child) /\indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count).
{ destruct Parent as[->|(Live & Par & Cell)].
- destruct((framed_stored_root_branch_row track) start s t h hp live kinds hdr node key len level ptr size M At Pool In Kind Nz N Sl Buf Keys Bound Low T E)as(Pf & Tf & Bf & Rf & Act).
pose proof((framed_tracked_typed_root_branch_row track) start s t h hp live kinds hdr node key len level ptr size arr count M At Pool In Kind Nz N Sl Buf Keys Bound Low T Data Range V Room E)as(Df & Vf).
exists node;auto 9.
- destruct((framed_indexed_interior_branch_row track) start s t h hp live kinds hdr root slot node key len level ptr size M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T E)as(Pf & Tf & Bf & Rf & Act).
pose proof((framed_tracked_typed_interior_branch_row track) start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool In Kind Nz N Sl R Par Cell Buf Keys Bound Low T Data Range V Room E)as(Df & Vf).
exists root;auto 9. }
destruct Result as(pub & Live & Pf & Tf & Bf & Rf & [Off|(i & I & On & Slot & Nd & Ch)] & Dt & Vt).
- left;exists pub;split;[exact Off|split;[exact Rf|split;[exists hp,live,kinds;exact(conj Pf(conj Dt(or_intror Live)))|auto]]].
- right;split;[|auto];set(next:=slot_address node i)in *;set(child:=theWord(memory t next))in *;exists pub,next,child.
split;[exact Live|split;[exact Rf|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Ch|split;[exact Nd|split;[unfold child;destruct(memory t next);reflexivity|exact(conj On(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qzbd6.

Module Qzbd7.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz907 Qza87 Qz3af.
Import Qz93a Qzaae Qza8f.
Import Qzbba Qzb6a Qzb6d Qz2ef.
Import Qz916 Qzbc0 Qzb1d Qzbc2 Qzba4 Qzb48.
Theorem tracked_allocating_typed_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->indexed_value_range h vp vl ->indexed_node_data s h live kinds ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count.
Proof.
intros M B Site Pool Buf Range Data Descs RoomD N Len Ptr Size Run.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl Site)as(base & PH & Lo & Cap & Al).
rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(fresh_indexed_leaf_data s t h hp live kinds nib len vp vl ret Me Heap (conj Lo Cap) Al ltac:(lia) Blocks Data Range N Len Ptr Size Run)as(_ & More).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t hp ret (proj1 Me) Heap Cap Sc Run)as Fresh.
pose proof(tracked_fresh_frames_descriptors s t h hp arr count 64 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(split_allocated_leaf start s t h hp live kinds nib len vp vl ret M B Site Pool Buf N Len Ptr Size Run)as(R & P & Buf1).
split;[exact R|exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold extended_kind;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
Qed.


Theorem tracked_allocating_typed_extension `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len child arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->indexed_node_data s h live kinds ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\tracked_retained_typed_root s t h hp live kinds hp extension_block arr count.
Proof.
intros M B Site Pool Buf Valid Data Descs RoomD N Len Ch Run.
pose proof Pool as(_ & _ & _ & Heap & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl Site)as(base & PH & Lo & Cap & Al).
rewrite Heap in PH;injection PH as <-.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ne:child<>hp).
{ intro Eq;subst child;destruct Valid as[Zero|In];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp In);pose proof(trie_minimum_block(kinds hp));lia]. }
destruct(fresh_indexed_extension_data s t h hp live kinds nib len child ret Me Heap (conj Lo Cap) Al Blocks Data Ne N Len Ch Run)as(_ & More).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret (proj1 Me) Heap Cap Sc Run)as Fresh.
pose proof(tracked_fresh_frames_descriptors s t h hp arr count 56 ret Fresh Descs RoomD ltac:(lia))as Ds.
destruct(split_allocated_extension start s t h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
split;[exact R|exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block)].
split;[exact P|split;[exact More|split;[exact Ds|split;[right;reflexivity|split]]]].
- unfold extended_kind;destruct(decide _);congruence.
- split;[|exact Buf1];intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp In);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
Qed.


Theorem framed_tracked_typed_split_edge (track:bool) `{pair_check : DescriptorPairCheck} {F}(s t:state 64 F)h hp live kinds hdr br child i idx name arr count:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->has_word s(strlit "br")br ->has_word s name child ->child<>br ->indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_edge idx name,s)=(None,t) ->
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros P In Kind V T Low Small I Br Ch Ne Data Desc Room E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(stored_word s t addr(Var Local name)(slot_address br i)child A Ch E)as(_ & Cell & Away).
destruct P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
assert(W:forall a,memory t a=if decide(a=slot_address br i)then Word child else memory s a)by(intros;destruct(decide _)as[->|N];[exact Cell|exact(Away _ N)]).
exact(tracked_write_indexed_child s t h hp live kinds br (32+i*8) child arr count Blocks In ltac:(lia) ltac:(rewrite Kind;change(32+i*8+8<=176);lia)
ltac:(exists br;split;[exact In|right;rewrite Kind;exists i;auto])Ne W Data Desc Room ltac:(specialize(Above br In);lia)).
Qed.
End Qzbd7.

Module Qzbd8.
Import Qza3a.
Import Qzbab.
Import Qz3d4 Qzb2 Qzb1d Qzcc.
Import Qz2c1.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916.
Import Qz918 Qzb1d Qzaae Qza3f Qz940 Qza8f Qz8e9 Qz936 Qza02.
Import Qza87 Qz93a.
Import Qzbd7 Qzbc5 Qzbc0 Qzb48 Qzb6d Qzb6a Qzba4 Qzb20 Qza3c.
Theorem framed_tracked_typed_old_suffix_wrap (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_old_wrap s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->split_buffer s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->has_word s(strlit "br")br ->has_word s(strlit "child")child ->
has_word s(strlit "seg")seg ->has_word s(strlit "sal")(sl-pl)%w ->has_word s(strlit "pl")pl ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_old_wrap,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Data Desc Room Run.
let q:=eval hnf in split_old_wrap in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es) end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args (split_edge (suffix_byte(strlit "seg"))(strlit "ex")),s)=(None,t)) in Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:split_buffer s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(split_buffer_suffix _ _ _ _ _ _ _ _ Buf);unfold off;rewrite frame_slot_offset by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':has_word en(strlit "nib")(seg+off)%w /\has_word en(strlit "nlen")(sl-off)%w /\has_word en(strlit "child")child).
{ unfold en,off,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & C).
pose proof((framed_split_extension_table track) start en u h hp live kinds (seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(tracked_allocating_typed_extension start en u h hp live kinds (seg+off)%w(sl-off)%w child arr count val M B Enter Pool Suf Valid Data Desc Room N L C Alloc)as(-> & nh & more & ks & P2 & Du & Vu & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "ex")hp /\has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Ex & Seg2 & Pl2);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(suffix_nibble_index after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i & Small & Idx).
destruct((framed_stored_split_edge track) after fin h nh more ks hdr br hp i(suffix_byte(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf & Tf & Last & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(trie_minimum_block(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track) after fin h nh more ks hdr br hp i(suffix_byte(strlit "seg"))(strlit "ex") arr count P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Ne Du Vu Room Store)as(Df & Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.





Theorem framed_tracked_typed_new_suffix_leaf (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_leaf_bind s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->split_buffer s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->has_word s(strlit "br")br ->has_word s(strlit "idx")(n2w i) ->
has_word s(strlit "rk")rk ->has_word s(strlit "kal")(rl-pl)%w ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_leaf_bind,s)=(None,t) ->tracked_retained_typed_root s t h hp live kinds br branch_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Data Range Desc Room Run.
let q:=eval hnf in split_leaf_bind in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(split_edge(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:split_buffer s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(split_buffer_suffix _ _ _ _ _ _ _ _ Buf);unfold off;rewrite frame_slot_offset by(pose proof(w2n_lt rl);lia);lia).
assert(Args':has_word en(strlit "nib")(rk+off)%w /\has_word en(strlit "nlen")(rl-off)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,off,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & P & Len).
destruct((framed_returning_leaf_constructor track) start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_ & _ & Tu & _).
destruct(tracked_allocating_typed_leaf start en u h hp live kinds (rk+off)%w(rl-off)%w ptr size arr count val M B Enter Pool Suf Range Data Desc Room N L P Len Alloc)as(-> & nh & more & ks & P2 & Du & Vu & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "lf")hp /\has_word after(strlit "idx")(n2w i))by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Lf & Id);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct((framed_stored_split_edge track) after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf & Tf & Last & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
assert(Ne:hp<>br)by(intro Eq;subst br;pose proof(proj1 Blocks hp Live);pose proof(trie_minimum_block(kinds hp));lia).
destruct((framed_tracked_typed_split_edge track) after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf") arr count P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Ne Du Vu Room Store)as(Df & Vf).
split;[exists nh,more,ks;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]|exact Tf].
Qed.





Theorem framed_tracked_typed_new_split_side (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_new_side s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->
split_buffer s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->has_word s(strlit "br")br ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_new_side,s)=(Some(panSem.Return ret),t) ->ret=ValWord br /\tracked_retained_typed_root s t h hp live kinds br branch_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V Data Range Descs Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(kal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Body) as(u & Choice & Return) end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _)) as Site.
assert(L:has_word en(strlit "br")br /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE & Pe & Ve).
assert(BrU:has_word u(strlit "br")br).
{ unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "br")p eq_refl _ _ _ Choice I) end;exact BrE. }
destruct(encoding_return u _ (Var Local(strlit "br")) br ret BrU Return) as(-> & ->);split;[reflexivity|].
assert(Args:has_word en(strlit "rk")rk /\has_word en(strlit "pl")pl /\has_word en(strlit "kal")(rl-pl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K & PlE & Kal);pose proof(branch_guard en _ (rl-pl)%w(n2w 0) Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(take_true _ _ _ _ G)in Choice.
destruct(tracked_typed_terminal_post en u h hp live kinds br (strlit "vptr")(strlit "vlen")ptr size arr count Pool In Kind BrE Pe Ve Data Range Descs Room Choice)as(nh & more & ks & Pf & Du & Vu & Member & Kbr & _ & Grow & Keep).
split;[exists nh,more,ks;auto 9|exact((framed_split_terminal_table track) en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(take_false _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite <-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtDec Choice)as(iw & last & ReadI & AtSeq & Run & ->).
destruct(suffix_nibble_index en h hp live kinds rk rl pl(strlit "rk") Buf Less K PlE)as(i & Small & I);change(eval en(suffix_byte(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as <-.
destruct(seq_done _ _ _ _ Run)as(z & Check & Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in * end.
pose proof(mpt_fail_guard _ _ inner z(path_code _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:has_word inner(strlit "br")br /\has_word inner(strlit "idx")(n2w i) /\has_word inner(strlit "rk")rk /\has_word inner(strlit "kal")(rl-pl)%w /\has_word inner(strlit "pl")pl /\has_word inner(strlit "vptr")ptr /\has_word inner(strlit "vlen")size)by(unfold inner,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI & Id & Ki & Ka & PlI & Pi & Vi);exact((framed_tracked_typed_new_suffix_leaf track) start inner last h hp live kinds hdr br rk rl pl i ptr size arr count M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Data Range Descs Room Alloc).
Qed.
End Qzbd8.

Module Qzbd9.
Import Qza3a.
Import Qzbab.
Import Qza8a.
Import Qz93a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz918 Qz916 Qzcc Qz2c1 Qz3d7 Qz3d4.
Import Qz919.
Import Qzaf6 Qzb1e Qzb20 Qzb1d Qza8f Qz8e9 Qz936 Qza02.
Import Qzbd7 Qzbd8 Qzbc0 Qzb6d Qzb48 Qzb6a Qzbba Qzbb7 Qzba4 Qz2ef.
Definition framed_tracked_typed_suffix_update (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached Qz15.entry_call start split_suffix_body s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->
split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds rk rl ->(index_table_frame track) s hdr ->
has_word s(strlit "br")br ->has_word s(strlit "child")child ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->child<>br ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(split_suffix_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\tracked_retained_typed_root s t h hp live kinds br branch_block arr count /\(index_table_frame track) t hdr.





Theorem framed_tracked_typed_suffix_update_closed (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_suffix_update track) start h hdr arr count.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem Ne Data Range Desc Room E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(sal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Body) as(u & Direct & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Rest) as(z & Wrap & Last) end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _)) as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct)) as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _)) as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap)) as LastAt.
assert(L:has_word en(strlit "br")br /\has_word en(strlit "child")child /\has_word en(strlit "seg")seg /\has_word en(strlit "pl")pl /\has_word en(strlit "sal")(sl-pl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be & Ce & Seg & PlE & Sal).
assert(First:split_path_pool u h hp live kinds /\indexed_node_data u h live kinds /\tracked_indexed_descriptor_values u arr h count /\(index_table_frame track) u hdr /\forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l).
{ destruct(selected_normal_arm start en u _ _ _ DirAt Direct)as[(_ & Put)|(_ & Skip)].
- destruct(suffix_nibble_index en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i & Small & Id).
destruct((framed_stored_split_edge track) en u h hp live kinds hdr br child i(suffix_byte(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu & Tu & Keep & _).
destruct((framed_tracked_typed_split_edge track) en u h hp live kinds hdr br child i(suffix_byte(strlit "seg"))(strlit "child")arr count Pool Live Kind Valid Tab Low Small Id Be Ce Ne Data Desc Room Put)as(Du & Vu);auto 6.
- rewrite evaluate_eqn in Skip;injection Skip as <-;auto 6. }
destruct First as(Pu & Du & Vu & Tu & KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in * end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in * end.
assert(Ku:forall k w,framed k direct=true ->has_word en k w ->has_word u k w)by(intros k w Fd H;unfold has_word;rewrite(framed_sound k direct Fd _ _ _ Direct I);exact H).
assert(Second:tracked_retained_typed_root u z h hp live kinds br branch_block arr count /\(index_table_frame track) z hdr).
{ destruct(selected_normal_arm start u z _ _ _ WrapAt Wrap)as[(Act & Alloc)|(_ & Skip)].
- exact((framed_tracked_typed_old_suffix_wrap track) start u z h hp live kinds hdr br child seg sl pl arr count M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku (strlit "br") _ eq_refl Be)(Ku (strlit "child") _ eq_refl Ce)(Ku (strlit "seg") _ eq_refl Seg)(Ku (strlit "sal") _ eq_refl Sal)(Ku (strlit "pl") _ eq_refl PlE)Du Vu Room Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as <-;split;[exists hp,live,kinds;auto 9|exact Tu]. }
destruct Second as((nh & more & ks & Pz & Dz & Vz & Bz & Kz & Grow & KeepZ) & Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->has_word s k w ->has_word z k w).
{ intros k w Fd Fw Different H;unfold has_word;rewrite(framed_sound k wrap Fw _ _ _ Wrap I),(framed_sound k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct((framed_tracked_typed_new_split_side track) start z fin h nh more ks hdr br rk rl pl ptr size arr count ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf)) Rem Low Tz(K(strlit "br") _ eq_refl eq_refl ltac:(discriminate) Br)(K(strlit "rk") _ eq_refl eq_refl ltac:(discriminate) Rk)(K(strlit "rl") _ eq_refl eq_refl ltac:(discriminate) Rl)(K(strlit "pl") _ eq_refl eq_refl ltac:(discriminate) Pl)(K(strlit "vptr") _ eq_refl eq_refl ltac:(discriminate) P)(K(strlit "vlen") _ eq_refl eq_refl ltac:(discriminate) V)Dz Range Vz Room Last)as(R & (nh2 & final & tags & Pf & Df & Vf & Bf & Kf & Grow2 & KeepF) & Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Df|split;[exact Vf|]]];split;[exact Bf|split;[exact Kf|split]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1 & X);destruct(Grow2 n H1)as(H2 & Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.




Theorem framed_tracked_typed_extension_split_body (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start split_extension_body s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
split_buffer s h hp live kinds rk rl ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(split_extension_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\tracked_retained_typed_root s t h hp live kinds hp branch_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem Data Range Desc RoomD E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(x & last & Read & _ & At1 & Run1 & ->).
pose proof(node_field_value s node 32 seg x N Seg Read) as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1) as(y & end2 & Read2 & _ & At2 & Run2 & ->).
pose proof(node_field_value a node 40 sl y Na Size Read2) as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
assert(Nb:has_word b(strlit "node")node) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2) as(z & end3 & Read3 & _ & At3 & Run3 & ->).
destruct(memory s(node+n2w 48)%w) as[child] eqn:Cell;pose proof(node_field_value b node 48 child z Nb Cell Read3) as ->.
set(c:=set_var(strlit "child")(ValWord child)b) in *.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At3 Run3) as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & Shape & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
pose proof(path_code _ _ (proj1 M) _ _ At3) as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(_ & _ & _ & H0 & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & Lo & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(fresh_indexed_branch_data en u h hp live kinds val(path_mapped _ _ _ _ M Enter) H0(conj Lo Cap)Al Blocks Data Alloc)as(_ & Du).
pose proof(branch_fresh en u hp val Code H0 Cap Al Alloc)as Fresh0.
pose proof(tracked_fresh_frames_descriptors en u h hp arr count 176 val Fresh0 Desc RoomD ltac:(lia))as Vu.
destruct(branch_fresh en u hp val Code H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tu:(index_table_frame track) u hdr)by(apply((transport_index_table_frame track) en u hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(split_allocated_branch start en u h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "br")hp /\has_word after(strlit "child")child /\has_word after(strlit "seg")seg /\has_word after(strlit "sl")sl /\has_word after(strlit "rk")rk /\has_word after(strlit "rl")rl /\has_word after(strlit "pl")pl /\has_word after(strlit "vptr")ptr /\has_word after(strlit "vlen")size).
{ unfold after,c,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br & Ch & Se & Sl & K & L & Pf & Pt & Sz).
pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind) Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(live_child live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(live_child live child)in Edge.
set(nh:=heap_next hp(n2w 176));set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp branch_block).
assert(Pu:split_path_pool after h nh more ks)by exact New.
assert(BrLive:more hp)by(right;reflexivity).
assert(BrKind:ks hp=branch_block)by(unfold ks,extended_kind;destruct(decide _);congruence).
assert(Grow:forall x,live x ->more x /\ks x=kinds x).
{ intros x X;split;[left;exact X|unfold ks,extended_kind;destruct(decide _)as[->|_];[pose proof(proj1 Blocks hp X);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]. }
pose proof Keep as Preserve.
assert(Ne:child<>hp)by(intro Eq;subst child;destruct Edge as[Z0|I0];[subst hp;change(2701131776<=0)in Lo;lia|pose proof(proj1 Blocks hp I0);pose proof(trie_minimum_block(kinds hp));lia]).
assert(NewChild:live_child more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct((framed_tracked_typed_suffix_update_closed track) start h hdr arr count M B Low after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Ne Du Range Vu RoomD Tail)as(R & (endhp & finlive & finks & Pfin & Dfin & Vfin & Mem & Rkind & Grow2 & Last) & Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|]]];split;[exact Mem|split;[exact Rkind|split]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2 & K2);destruct(Grow2 n V2)as(V3 & K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qzbd9.

Module Qzbda.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qza8f Qzaae Qza3f Qz8e9 Qz936 Qza02.
Import Qzbd7 Qzbc0 Qzb6d Qzba4 Qzb48.
Theorem framed_tracked_typed_split_wrap (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds hdr seg pl br arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start extension_wrap s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg pl ->live br ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->has_word s(strlit "seg")seg ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(extension_wrap,s)=(None,t) ->exists r k,has_word t(strlit "r")r /\(r=br \/ r=hp) /\tracked_retained_typed_root s t h hp live kinds r k arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br Data Desc Room E.
let p:=eval hnf in extension_wrap in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no) end.
change(evaluate(If test alloc direct,s)=(None,t)) in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice.
destruct(eval s test) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G)) as Side.
destruct(negb _) eqn:T in Choice,Side.
- destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Enter:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Se,Pl,Br in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")seg /\has_word en(strlit "nlen")pl /\has_word en(strlit "child")br).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N & L & C).
pose proof((framed_split_extension_table track) start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(tracked_allocating_typed_extension start en z h hp live kinds seg pl br arr count v M B Enter Pool Buf(or_intror In)Data Desc Room N L C Run)as(-> & Post).
exists hp,extension_block;split;[reflexivity|split;[right;reflexivity|exact(conj Post Tz)]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t)) in Choice.
rewrite(assign_from_word _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[left;reflexivity|split;[exists hp,live,kinds;auto 9|exact Tab]]].
Qed.
End Qzbda.

Module Qzbdb.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qzaf6 Qzaf7 Qza8f Qz940 Qza8a Qz936 Qza02 Qz8e9.
Import Qzbd9 Qzbda Qzbc0 Qzb6d Qzb48 Qzba4.
Theorem framed_tracked_typed_extension_mismatch (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start extension_mismatch s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(extension_mismatch,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r tag arr count /\(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining Data Range Desc Room E.
let p:=eval hnf in extension_mismatch in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es extension_wrap,s)=(None,t)) in E.
pose proof(normal_bind_clock _ _ _ _ _ s t E) as Tick.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & fin & Args & Look & Run & Wrap & ->).
assert(Call:Qz1d0.entry_call s(strlit "_split_extension")es pc ls rt) by(exists vs;auto).
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(split_extension_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "node")node /\has_word en(strlit "rk")(key+level)%w /\has_word en(strlit "rl")(len-level)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size /\has_word en(strlit "pl")pl).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd & Rk & Rl & Pt & Sz & Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct((framed_tracked_typed_extension_split_body track) start en z h hp live kinds hdr node (key+level)%w(len-level)%w seg sl pl ptr size arr count v M B Site Pool In Kind(split_buffer_suffix s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Data Range Desc Room Run)as(-> & (nh & more & ks & Pz & Dz & Vz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(End:reached Qz15.entry_call start extension_wrap after) by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track) start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(split_buffer_prefix s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r & tag & R & Age & (endhp & final & tags & Pfin & Dfin & Vfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End Qzbdb.

Module Qzbdc.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qzaf5 Qzaf8 Qzaf6 Qz94a Qz911 Qz913 Qzadc Qzb1b Qz209 Qza8f Qz2fb.
Import Qzbdb Qzbc0 Qzbc8 Qzb48 Qzb6d Qzba4.
Theorem framed_tracked_typed_insert_extension (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_extension s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->has_word s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_extension,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r tag arr count /\(index_table_frame track) t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N (K & Len & Lv & P & V) Off Bound Low T Data Range Desc Room E.
destruct(reached_extension_arms start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Site),(reached_domain _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qzb1b.reached_byte_order _ _ _ _ Site),(Qzb1b.reached_byte_order _ _ _ _ At);reflexivity).
destruct(split_read_frame s en h hp live kinds Mem Gl D BE)as(Pen & Ben).
assert(Te:(index_table_frame track) en hdr)by(apply((transport_index_table_frame track) s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:has_word en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct((framed_stored_matched_extension track) en fin h hp live kinds hdr node (path_code _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_ & _ & _ & R & On & Ns & Nc & Valid & _ & M1 & G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(tracked_indexed_memory_frame s en h live kinds arr count Mem Data Desc)as(De & Ve).
destruct((framed_tracked_typed_extension_mismatch track) start en fin h hp live kinds hdr node key len level seg sl pl ptr size arr count M B Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep (strlit "key") _ ltac:(repeat split;discriminate) K)(Keep (strlit "level") _ ltac:(repeat split;discriminate) Lv)(Keep (strlit "klen") _ ltac:(repeat split;discriminate) Len)
(Keep (strlit "vptr") _ ltac:(repeat split;discriminate) P)(Keep (strlit "vlen") _ ltac:(repeat split;discriminate) V) Se Sl Pl ltac:(rewrite Mem;exact Seg) ltac:(rewrite Mem;exact Size) Bound Short Blen De Range Ve Room Run)as(r & tag & R & Age & (nh & more & ks & Pf & Dfin & Vfin & Hit & Kr & Grow & Buff) & Tf).
destruct(split_read_frame fin t h nh more ks RetMem RetGl D2 B2)as(Pt & Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold has_word;rewrite(framed_sound(strlit "go")extension_mismatch eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split;[exact Age|split]]].
+ destruct(tracked_indexed_memory_frame fin t h more ks arr count RetMem Dfin Vfin)as(Dend & Vend).
exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Dend|split;[exact Vend|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]]]].
+ apply((transport_index_table_frame track) fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End Qzbdc.

Module Qzbdd.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee.
Import Qz949 Qz938 Qz86b Qz112 Qz2f7 Qz8c1 Qz2fc Qz937.
Import Qza75 Qza63 Qza02 Qz94a.
Import Qzad8 Qz434 Qz2fb Qz706.
Import Qzb1c Qzb21 Qzae7 Qzadc Qz910 Qz707 Qza8f.
Import Qzbdc Qzbc0 Qzbc8 Qzb48 Qzb6d Qzba4 Qzbca Qz8e9.
Theorem framed_tracked_typed_extension_dispatch (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_choice,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r tag arr count /\(index_table_frame track) t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\
indexed_node_data t h live kinds /\tracked_indexed_descriptor_values t arr h count /\forall a,indexed_child_slot live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table Data Range Desc Room E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 2) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 2)) by reflexivity.
destruct(reject_hash_normal en x (n2w 2) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 2)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 2)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 2)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_true _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _ (If ?g ?yes (If ?f ?m ?n)) _=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes (If f m n) u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _).
pose proof(invalidate_indexed_node en u h hp live kinds node C Blocks In Ne Data W)as Du.
pose proof(proj1 Blocks node In)as Hi;pose proof(w2n_lt hp)as Cap.
pose proof(tracked_invalidate_older_descriptors en u h arr count node C Ne Desc Room ltac:(specialize(Above node In);lia) ltac:(rewrite Kind in Hi;change(w2n node+56<=w2n hp)in Hi;lia) W)as Vu.
destruct((framed_tracked_typed_insert_extension track) start u z h hp live kinds hdr node key len level ptr size arr count M B Ext Post In Kind(KeepBuf _ _ Buf) Nu Args Off Bound Low Tu Du Range Vu Room Choice)as[(r & tag & R & Done & Age & (nh & more & ks & Pf & Dz & Vz & Hit & Kr & Grow & Bf) & Tf)|(R & On & Ns & Nc & Valid & Mem & Gl)].
- left;exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact Done]|split;[exact Age|split;[exists nh,more,ks;split;[exact Pf|split;[exact Dz|split;[exact Vz|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]]]|exact Tf]]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D & _ & BE & _);destruct(split_read_frame u z h hp live kinds Mem Gl D BE)as(Pz & Bz).
assert(Tz:(index_table_frame track) z hdr)by(apply((transport_index_table_frame track) u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
destruct(tracked_indexed_memory_frame u z h live kinds arr count Mem Du Vu)as(Dz & Vz).
right;cbv zeta;change(memory(leave_local s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact On]|split;[apply leave_word;[discriminate|exact Ns]|split;[apply leave_word;[discriminate|exact Nc]|split;[exact Valid|split;[exact Dz|split;[exact Vz|]]]]]]]]]].
intros a Hit;destruct(invalidate_footprint en u node C Ne W)as(_ & Away).

pose proof(live_cache_disjoint (w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia) Blocks In(indexed_slot_structural _ _ _ Hit))as Out;apply Away;unfold cache_cell in Out;tauto.
Qed.
End Qzbdd.

Module Qzbde.
Import Qza3a.
Import Qzbab.
Import Qzb6a.
Import Qzba4 Qz8e9.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaf4 Qzb22 Qz926 Qza8f.
Import Logic.FunctionalExtensionality.
Import Qzbd6 Qzbdd Qzbd1 Qzbc8 Qzada Qzb24 Qzbc0 Qzb6d.
Theorem framed_tracked_typed_extension_rows_closed (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track) start h hdr arr count.
Proof.
intros M Base s t hp live kinds root oldslot node key len level ptr size At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table Data Range Desc Room E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof((framed_tracked_typed_extension_dispatch track) start en z h hp live kinds node key len level ptr size hdr arr count M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Data Range Desc Room Choice)as Act.
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r & tag & R & Off & Age & (nh & more & ks & Pz & Dz & Vz & Hit & Kr & Grow & Bz) & Tz)|(Pz & Tz & Bz & R & On & Ns & Nc & Valid & Dz & Vz & OldCells)].
- destruct((framed_stored_insert_tail track) z fin h nh more ks hdr root oldslot r C Pz Tz Low(insertion_parent_inherited _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & _).
assert(EndData: indexed_node_data fin h more ks /\ tracked_indexed_descriptor_values fin arr h count).
{ destruct Parent as[Zero|(_ & parent & Pin & Link)].
- subst oldslot;destruct(root_insert_tail_frame z fin r C(proj1 Sz)R Tail)as(_ & Mem & _);exact(tracked_indexed_memory_frame z fin h more ks arr count Mem Dz Vz).
- destruct(Grow parent Pin)as(LiveP & Kp);assert(Apart:r<>parent).
{ intro Eq;subst r;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks parent Pin);pose proof(trie_minimum_block(kinds parent));lia. }
assert(Link2:parent_slot_kind(ks parent)parent oldslot)by(rewrite Kp;exact Link).
destruct((framed_tracked_typed_interior_tail track) z fin h nh more ks hdr parent oldslot r arr count C Pz Tz Low LiveP Link2(or_intror Hit)Apart(proj1 Sz)R Dz Vz Room Tail)as(_ & Df & Vf & _);exact(conj Df Vf). }
destruct EndData as(Df & Vf).
left;exists pub;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ Off)|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[exists nh,more,ks;exact(conj Pf(conj Df(or_intror Live)))|exact(conj Vf Tf)]]].
- destruct((framed_stored_insert_tail track) z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & Bf & Mem & Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_ & Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf & Cf).
assert(EqMem:memory fin=memory z)by(apply functional_extensionality;exact Same).
destruct(tracked_indexed_memory_frame z fin h live kinds arr count EqMem Dz Vz)as(Df & Vf).
right;split;[|exact(conj Df Vf)];set(next:=(node+n2w 48)%w)in *;set(child:=theWord(memory z next))in *.
exists pub,next,child;split;[exact Live|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[exists node;split;[exact In|left;auto]|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[exact Valid|split;[repeat(apply leave_word;[discriminate|]);exact Cf|split]]]]]].
+ change(memory fin next=Word child);rewrite Same;unfold child;destruct(memory z next);reflexivity.
+ split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|exact(conj Pf(conj Tf(Bf _ _ Bz)))].
Qed.
Definition tracked_typed_extension_rows_closed `{pair_check : DescriptorPairCheck} {F} := @framed_tracked_typed_extension_rows_closed true pair_check F.
End Qzbde.

Module Qzbdf.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz92b Qz925 Qz92e Qz930.
Import Qz94c Qz931 Qz92a Qz926.
Import Qza02 Qz432 Qzbcc Qzbcd Qz94d Qzbce Qzba4 Qzb6d Qzb48 Qzb9c Qzbb4 Qzbb0.
Local Opaque guestAst guest_table evaluate.
Theorem tracked_typed_leaf_insert_update `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h node vp vl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(path_insert_leaf_update start s t h node M B At H Old Own Cell Nz Tag E)as(q & Hq & Q & Tree).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key & len & hp & live & kinds & Pair & Pool & (Data & [Z|In]) & Buf);[contradiction|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
assert(Kind:kinds node=leaf_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) vp vl) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(tracked_typed_leaf_root_insertion start entry z h hp live kinds node key len (n2w 0) vp vl arr count v M B Visit N Pool In Kind Nz Buf0 Keys Data Range Descs Room Run)as(r & -> & Flds & Vz).
assert(R:has_word(set_var (strlit "root")(ValWord r)(set_locals(locals s)z))(strlit "root")r)by reflexivity.
unfold has_word in Q,R;rewrite R in Q;injection Q as <-.
exists r;exact(conj Hq(conj R(conj(join_returned_node_fields _ h r Tree Flds)Vz))).
Qed.
End Qzbdf.

Module Qzbe0.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.

Import Qz90f.
Import Qzadb Qzadc Qz94a Qz936 Qza02 Qzae4 Qzae5 Qz434 Qz926 Qz8e9.
Import Qzae8 Qzae9.
Import Qzb24.
Import Qzbd6 Qzbd4 Qzbd5 Qzba4 Qzbb0 Qzb6d Qzb48 Qzaf4.
Definition typed_insert_cursor {F}(s:state 64 F)(live:word64->Prop)(kinds:word64->trie_block_kind)(root slot node:word64):=
(slot=n2w 0 /\live node /\node<>n2w 0 /\(kinds node=extension_block \/kinds node=branch_block)) \/
(live root /\indexed_child_slot live kinds slot /\memory s slot=Word node /\live_child live node).
Theorem framed_tracked_typed_cursor_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track) start h hdr arr count ->reached Qz15.entry_call start insert_row s ->
split_path_pool s h hp live kinds ->typed_insert_cursor s live kinds root slot node ->has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_row,s)=(None,t) ->(framed_tracked_typed_row_outcome track) t h hp live kinds hdr key len arr count.
Proof.
intros M B Ext At Pool Cursor N Sl R Buf Keys Bound Low T Data Range V Room E.
assert(Par:slot=n2w 0 \/(live root /\indexed_child_slot live kinds slot /\memory s slot=Word node))by(destruct Cursor as[(Z & _)|(Live & P & Cell & _)];auto).
assert(ExtPar:insertion_parent live kinds root slot /\(slot=n2w 0 \/memory s slot=Word node))by(unfold insertion_parent;tauto).
assert(Non:live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->(framed_tracked_typed_row_outcome track) t h hp live kinds hdr key len arr count).
{ intros I Nz [K|K].
- exact(Ext s t hp live kinds root slot node key len level ptr size At Pool I K Nz N Sl R (proj1 ExtPar)(proj2 ExtPar) Buf Keys Bound Low T Data Range V Room E).
- exact((framed_tracked_typed_branch_outcome track) start s t h hp live kinds hdr root slot node key len level ptr size arr count M At Pool I K Nz N Sl R Par Buf Keys Bound Low T Data Range V Room E). }
destruct Cursor as[(_ & I & Nz & K)|(Live & Parent & Cell & Ch)];[exact(Non I Nz K)|].
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact((framed_tracked_typed_interior_null_row track) start s t h hp live kinds hdr root slot key len level ptr size arr count M B At Pool Live N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
- destruct Ch as[Z|I];[contradiction|];destruct(kinds node)eqn:Kind.
+ destruct Data as(_ & _ & Edges);specialize(Edges node I);rewrite Kind in Edges;contradiction.
+ left;exists root;exact((framed_tracked_typed_interior_leaf_row track) start s t h hp live kinds hdr root slot node key len level ptr size arr count M B At Pool Live I Kind Nz N Sl R Parent Buf Keys Bound Low T Data Range V Room E).
+ apply Non;auto.
+ apply Non;auto.
Qed.




Theorem framed_tracked_typed_insert_loop (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track) start h hdr arr count ->
forall s t hp live kinds root slot node key len level ptr size,reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->has_word s(strlit "result")root ->has_word s(strlit "slot")slot ->has_word s(strlit "node")node ->
split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->typed_insert_cursor s live kinds root slot node ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->
tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While descent_guard insert_row,s)=(None,t) ->
exists r,has_word t(strlit "result")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count /\(index_table_frame track) t hdr.
Proof.
intros M B Low Ext s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds root slot node key len level ptr size At Go Res Sl N Pool Table Cursor Buf Keys Bound Data Range Desc Room E.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track) start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)
as[(r & Off & R & Pr & Du & Tt)|((pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB) & Du & Vu)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz15.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr") ptr eq_refl V0);assert(SU:=Keep(strlit "vlen") size eq_refl S0).
unfold has_word in PU,V,SU,Size;rewrite V in PU;injection PU as <-;rewrite Size in SU;injection SU as <-.
exact(IH (clock u) ltac:(lia) u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd P T (or_intror(conj Vpub(conj Slot(conj Link Ch)))) KeyB(conj K(conj L(conj Lv(conj V Size)))) Fit Du Range Vu Room E).
Qed.
End Qzbe0.

Module Qzbe1.
Import Qza3a.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz86b Qz112 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.
Import Qz94b.
Import Qza02 Qz7ca.
Import Qzbdf Qzbe0 Qzbd6 Qzbb0 Qzba4 Qzb6d Qzb48 Qzbcd Qzb9c.
Theorem framed_tracked_typed_internal_insert_body (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len ptr size arr count ret hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track) start h hdr arr count ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->leaf_row_keys s key len(n2w 0)ptr size ->(index_table_frame track) s hdr ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count /\(index_table_frame track) t hdr.
Proof.
intros M B Low Ext At Nd Pool In Nz Kind Buf Keys Table Data Range Desc Room Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len(n2w 0)ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_tracked_typed_insert_loop track) start h hdr arr count M B Low Ext entry u hp live kinds (n2w 0)(n2w 0)node key len(n2w 0)ptr size Site eq_refl eq_refl eq_refl N Pool Table (or_introl(conj eq_refl(conj In(conj Nz Kind)))) Buf Args (N.le_0_l _) Data Range Desc Room Loop)as(r & R & Ready & Vz & Tab).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.




Import Qz8e8 Qz94d Qz92b Qz925.
Local Opaque guestAst guest_table evaluate.
Theorem framed_tracked_typed_internal_insert_update (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h node vp vl arr count hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->(framed_tracked_typed_extension_row track) start h hdr arr count ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(buffered_typed_root s h node Own Typed Cell)as(key & len & hp & live & kinds & Pair & Pool & (Data & [Z|In]) & Buf);[contradiction|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as T;destruct Tag as[Z|Z];rewrite Z in T;destruct(kinds node);try discriminate T;auto).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) vp vl) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct((framed_tracked_typed_internal_insert_body track) start entry z h hp live kinds node key len vp vl arr count v hdr M B Low Ext Visit N Pool In Nz Kind Buf Keys Table Data Range Descs Room Run)as(r & -> & TypedR & Vz & _).
exists r;split;[|split;[|exact(conj TypedR Vz)]];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
Definition tracked_typed_internal_insert_update `{pair_check : DescriptorPairCheck} {F} := @framed_tracked_typed_internal_insert_update true pair_check F.
End Qzbe1.

Module Qzbe2.
Import Qzbab.
Import Qzbbf Qz428.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz92b Qz925 Qz92e Qz930.
Import Qz94c Qz931 Qz92a Qz926.
Import Qza02 Qz432 Qzbcc Qzbcd Qz94d Qzbce Qzba4 Qzb6d Qzb48 Qzb9c Qzbb4 Qzbb0.
Local Opaque guestAst guest_table evaluate.
Import Qzbde Qzbe1 Qzbdf Qzbce.
Theorem tracked_positive_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start setter_update_arm s ->
has_word s(strlit "m")h ->has_word s(strlit "root")old ->memory s h=Word old ->encoded_index_paths s h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->indexed_value_range h ptr len ->len<>n2w 0 ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Low Table Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec (w2n len) 0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n sponge_frontier<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0))) end.
{ cbn [eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn [ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(take_false _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[trie_block_tag]in Tag;intuition congruence. }
exact(tracked_typed_internal_insert_update start s t h old ptr len arr n hdr M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Low Table (tracked_typed_extension_rows_closed start h hdr arr n M B) Run).
Qed.
End Qzbe2.

Module Qzbe3.
Import Qzbab.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz381 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8de.
Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import Qz923 Qz925 Qz91d Qz91e.

Import Qza5e Qza5d Qza5a Qza59 Qza54 Qza02 Qz432.
Import Qza5f Qza7a Qz7ca.
Import Qzbaf Qzb9c Qzb9d Qzbb0 Qzbb2 Qzbb3 Qzb48 Qzba4 Qz936 Qzb6d Qz8b4.
Local Opaque guestAst guest_table evaluate.
Lemma structural_typed_handle {F}(s:state 64 F) h:typed_root_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import Qzbe2.
Theorem tracked_positive_descriptor_setter `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->tracked_descriptor_setter_effect start lower.
Proof.
intros M B s t h hdr arr n ptr len ret At H Typed Ptr Len (Valid & Nz) V Size Below (out & dst & O & D & OL & DL) Order Table E Time.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(returning_binding_route _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge)as(Hm & Data).
pose proof(setter_hash_above_sponge start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:key_workspace_end out<=w2n arr)by(unfold key_workspace_end;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _(proj1 M)_ _ At) Edge) as(pc & ls & rt & val & z & _ & _ & ->).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(reached_setter_conversion start s M B At)as(hp & argn & P & Cap & _).
assert(Credit:allocated_through(w2n hdr)(globals s)).
{ destruct Own as(p & o0 & d0 & root & sec & live & kinds & Ptr0 & _ & _ & Room & _);rewrite P in Ptr0;injection Ptr0 as <-;exists hp;split;[exact P|lia]. }
pose proof(indexed_any_key_table start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(indexed_key_allocation_floor start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge) as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & end_ & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail) as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read) as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(returning_sequence p q st end_ ret eq_refl Rest) as(before & Step & Store) end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _)) as Site.
assert(Data':encoded_index_paths(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':has_word row(strlit "vptr")ptr /\has_word row(strlit "vlen")len)by(unfold row,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(tracked_positive_typed_setter_arm start row before h hdr arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h (encoded_index_paths_valid row h Data') Fields) (proj1 Args') (proj2 Args') Valid Nz Ven Size Below T Step)as(r & Hafter & Rafter & Node & Vafter).
exact(tracked_publish_typed_indexed_root before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
Definition positive_descriptor_setter {F} := @tracked_positive_descriptor_setter positive_descriptor_check F.
End Qzbe3.

Module Qzbe4.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df Qzb1.
Import Qza52 Qz8e0 Qza02.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5cd.
Import Qza60 Qza5f Qz926 Qz923.
Import Qza61 Qza7c Qza7a Qz7ca.

Import Qzb67 Qz45f Qz26 Qz1a0 Qz1d1 Qzb9d Qzba5 Qzba7 Qzb9e Qzba4 Qzb48 Qzb6d Qzb2a Qz8da Qz8e9 Qzc.
Import Qzbaa Qzbaf Qzbe3.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)].
- exact(declaration_base _ _ _ D).
Qed.
End Qzbe4.

Module Qzbe5.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qza14.
Import Qzb67 Qzb9e Qzba5 Qzba4.
Import Qzba9 Qzba7 Qzbe4 Qzb33.
Theorem validated_transaction_trie input ctxt s0 k pre last hdr dst wd arr (n:N) mark ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\
evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\sponge_block_table b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved EndTime;eapply(typed_transaction_trie input ctxt s0 k pre last hdr dst wd arr n mark ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
Theorem validated_withdrawals_trie input ctxt s0 k s t hdr wd (n:N) ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved E Cut;eapply(typed_withdrawals_trie input ctxt s0 k s t hdr wd n ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
End Qzbe5.

Module Qzbe6.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Theorem returning_header_transaction_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists b last wd,reached payload_header_body en after_header_trie b /\evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\
has_word b(strlit "wr")wd /\w2n hdr<=w2n wd /\w2n wd+32<=w2n heap_limit /\allocated_through(w2n hdr)(globals b) /\sponge_block_table b hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M(declaration_base _ _ _ D)Site)as Layout.
destruct(payload_copy_older_words en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(header_copy_heap_floor en p (w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(older_words_at_indexed_transactions p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & B).
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(header_trie_payload_slot en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
destruct(returning_trie_descriptor_loads pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len ltac:(lia) Range)Nz))). }
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
destruct(validated_transaction_trie input ctxt s0 k pre last hdr dst wd arr n mark ret lower D Here End ltac:(exists mark;auto) T Dest Low Fit W HpM ReadA ReadN (fun H=>proj2(Ord H)) Bound ltac:(lia) Vpre Prior Saved ltac:(lia))as(b & Path & Rest & Out & CreditB & Tab).
exists b,last,wd;split;[exact(reached_trans _ _ _ _ _ _ To Path)|auto 8].
Qed.
End Qzbe6.

Module Qzbe7.
Import Qz8e.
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

Import Qzaa Qzf6 Qz6f.
Import Qz263 Qz102 Qz22.
Import string.
Import mlstring.
Import Ast.
Import Qzd Qzf.
Import Qz269 Qz5cd Qzb Qz9b Qz96 Qz8b Qz76.
Theorem returning_index_loop_count {F}(s t:state 64 F)arr n:
mapped s ->w2n arr<=w2n heap_limit ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")n ->has_word s(strlit "i")(n2w 0) ->
evaluate(While(fst trie_row_parts)trie_row,s)=(None,t) ->w2n n<=2147483648.
Proof.
intros M Cap Ar Nn I Run;destruct(N.le_gt_cases(w2n n)2147483648)as[Ok|Big];[exact Ok|exfalso].
assert(No:forall fuel (st:state 64 F) i,clock st=fuel ->i<=2147483648 ->mapped st ->has_word st(strlit "slice_arr")arr ->
has_word st(strlit "n")n ->has_word st(strlit "i")(n2w i) ->evaluate(While(fst trie_row_parts)trie_row,st)=(None,t) ->False).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i <- Small Map A N J E.
assert(G:eval st(fst trie_row_parts)=Some(ValWord(n2w 1))).
{ change(eval st(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 1)));cbn[eval];rewrite J,N;cbn [asm.word_cmp ValWord].
assert(L:((n2w i:word 64)<+n)%w=true)by(apply WORD_LO;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]);rewrite L;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(trie_row,dec_clock st))as[[o|]u]eqn:Row;[pose proof(byte_flow_sound trie_row eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E|].
destruct(N.eq_dec i 2147483648)as[->|Less].
- destruct(trie_row_reads (dec_clock st)u Map Row)as(w & Read & Range).
unfold trie_index,dec_clock in Read;rewrite eval_set_clock in Read;rewrite(indexed_eval _ _ _ _ _ 16 A J)in Read;injection Read as <-.
unfold indexed_word in Range;rewrite word_mul_n2w,frame_slot_offset in Range;change heapEnd with 33806089704 in Range;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia.
- pose proof(nested_stride_sound(strlit "i")trie_row 1 eq_refl(dec_clock st)(n2w i)J)as Step;rewrite Row,word_add_n2w in Step.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock st-1)in Drop.
apply(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(mapped_preserved _ _ _ _ Row Map));try assumption.
+ unfold has_word;rewrite(framed_sound(strlit "slice_arr")trie_row eq_refl _ _ _ Row Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound(strlit "n")trie_row eq_refl _ _ _ Row Logic.I);exact N. }
exact(No(clock s)s 0 eq_refl ltac:(lia) M Ar Nn I Run).
Qed.
End Qzbe7.

Module Qzbe8.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qzbe7 Qz61d.
Theorem returning_indexed_builder_count {F}(s t:state 64 F)arr n ret:
mapped s ->w2n arr<=w2n heap_limit ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")n ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->w2n n<=2147483648.
Proof.
intros M Cap A N Run;pose proof(reached_root(function_body guestFn_build_mpt_indexed)s)as At.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & z & last & _ & _ & _ & _ & _ & Site & Tail & _).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs2 & body2 & ls2 & rt2 & val2 & z2 & last2 & _ & _ & _ & _ & _ & Init & Body & _).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & [= <-] & _ & To & Phase & _).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in * end.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
destruct(Qzc7.seq_return_after index_loop _ head final ret(fun x y v X=>byte_flow_sound index_loop eq_refl x y _ X) Phase)as(post & Loop & _).
assert(Args:has_word head(strlit "slice_arr")arr /\has_word head(strlit "n")n).
{ unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(returning_index_loop_count head post arr n (path_mapped _ _ _ _ M To)Cap(proj1 Args)(proj2 Args)eq_refl Loop).
Qed.
End Qzbe8.

Module Qzbe9.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Import Qz2c0 Qzb30.
Import Qzb31 Qzb32.
Import Qzb33 Qzb61 Qzb5e Qza14.
Import Qzb67 Qzb9e Qzba5 Qzba6.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry ->indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->matched_builder_result entry hdr lower.
Import Qzbe8 Qzb61 Qzbe5.
Theorem returning_withdrawals_table input ctxt s0 k s t hdr wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(header_withdrawal_builder_state s t hdr wd ret Ms Floor W E)as(base & top & count & b & last & Hit & Phase & Read & Arr & Nn & Wb & Hp & Range & Limit & _).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:has_word entry(strlit "slice_arr")base /\has_word entry(strlit "n")count).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(returning_indexed_builder_count entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(validated_withdrawals_trie input ctxt s0 k s t hdr wd (w2n count) ret lower D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End Qzbe9.

Module Qzbea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d Qz1e0.
Import Qz907 Qz62f Qz62e Qz62d Qz1c5 Qz20f Qz14 Qz20e Qz13 Qzd2.
Theorem guest_decoder_hash_layout input (start s t:state 64 HostMemory) base scratch hash ret:
mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz15.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_hash_layout input start a t base scratch hash ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Low Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_hash_layout input(start s t:state 64 HostMemory)base scratch hash:
mapped start ->reached Qz15.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\has_word t(strlit "si")si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz1d0.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz15.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_hash_layout input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run) as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply bind_same|exact Layout].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qzbea.

Module Qzbeb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d Qz1e0.
Import Qz907 Qz62f Qz62e Qz62d Qz1c5 Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qzbea Qz65c Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459 Qz661 Qz660 Qz257 Qz258 Qz22.
Local Opaque guestAst evaluate_decls.
Theorem installed_decoder_hash_inputs input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base scratch fin,heap_ptr_at s base /\w2n scratch+32<=w2n base /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in has_word t(strlit "si")si /\payload_request_inputs(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz45f.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
destruct(decoder_length_workspace start s input_call M Base (initial_length_chunk _ _ D) eq_refl At) as(hash & Sh & h & Hh & Floor & _).
rewrite Hp in Hh;injection Hh as <-.
destruct(main_decoded_hash_layout input start s t base scratch hash M At Hp Sc Low Floor Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run) as(fin & Ht & Bound & Si & Hash).
destruct length_path_checks as(_ & Post & _).
assert(Keep:FLOOKUP(globals t)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk")) by(exact(run_keeps_key _ _ Post (input_call,s) (proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run)).
exists base,hash,fin;split;[exact Hp|];split;[exact Floor|];split;[exact(eq_trans Keep Sh)|];auto.
Qed.
End Qzbeb.

Module Qzbec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d.
Import Qz907 Qz62f Qz62e Qz62d Qz1c5 Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qzbea Qz65c Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459 Qz661 Qz660 Qz258 Qz22.
Import Qz675 Qz904 Qz6a2 Qz68a Qz505 Qz1e0 Qz6b2 Qzc7 Qza1.
Lemma request_hash_heap_weaken mem si lo hi scratch:w2n lo<=w2n hi ->payload_request_inputs mem si lo scratch ->payload_request_inputs mem si hi scratch.
Proof. intros Gap (S & H & pl & rq & n & Ptr & V & N & R & Sr & Gr & Counts & P);split;[exact S|];split;[lia|].
exists pl,rq,n;split;[exact Ptr|];split;[exact V|];split;[exact N|];split;[exact R|];split;[exact Sr|];split;[lia|];split;[exact Counts|];exact(payload_input_heap_weaken _ _ _ _ _ Gap P).
Qed.
Lemma request_hash_lookup (si out:word 64) pc ls rt:lookup_code guest_table(strlit "htr_new_payload_request")[ValWord si;ValWord out]=Some(pc,(ls,rt)) ->
pc=full_request_hash /\ls=(FEMPTY |+ (strlit "si",ValWord si) |+ (strlit "out",ValWord out)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(full_request_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem main_hash_protects_decoded_words {F}(s t:state 64 F) si out hp scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "root")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_request_inputs(memory s)si hp scratch ->evaluate(payload_hash_call,s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi Si O Sc Fit I E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs) in Args;cbn [extra.OPT_MMAP loc eval] in Args;rewrite Si,O in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(request_hash_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(installed_payload_request_frame en z hp si out scratch val M H Hi eq_refl eq_refl Sc Fit I Body) end.
Qed.
End Qzbec.

Module Qzbed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d Qz1e0.
Import Qz907 Qz62f Qz62e Qz62d Qz1c5 Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qzbea Qz65c Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459 Qz661 Qz660 Qz257 Qz258 Qz22.
Import Qzbeb Qzbec Qz675 Qz5f0 Qz904 Qz6b2 Qz68a Qz673 Qzed Qz432.
Local Opaque guestAst evaluate_decls.
Import Qz5d7 Qz307 Qz308 Qz306 Qz633 Qz5d8 Qz5d5 Qz248 Qz30f.
Definition verify_binding_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "verify_stateless_new_payload")|_=>false end.
Example verify_writer_check:forallb(excluded_entry verify_binding_mark Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hash_keeps_allocated {F}(s t:state 64 F) low:
mapped s ->allocated_through low(globals s) ->evaluate(payload_hash_call,s)=(None,t) ->allocated_through low(globals t).
Proof.
intros M Floor Hash.
assert(Path:reached hash_then_verify s verify_call t) by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Hash)]).
refine(runtime_heap_floor hash_then_verify s low (proj1 M) _ verify_binding_mark verify_writer_check
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Floor verify_call t Path eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) hash_then_verify s q y (proj1 M)
ltac:(vm_compute;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qzbed.

Module Qzbee.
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
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz634.
Import Qz462 Qz45c Qz1f1 Qz45b Qzed Qz45f Qz14 Qzaf Qzc1 Qz1dd Qz509 Qze.
Definition decoder_entry_arenas p:=forall F(s u:state 64 F),mapped s ->guest_arenas s ->
reached p s input_call u ->guest_arenas u.
Definition outside_main f:=negb(bool_decide(f=strlit "main")).
Example decoder_only_main:forallb(excluded_entry decode_mark outside_main)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded p:excludes_site decode_mark outside_main p=true ->decoder_entry_arenas p.
Proof.
intros Q F s u M P R;pose proof(excluded_reach _ _ decoder_only_main p s input_call u (proj1 M) Q R) as X;discriminate X.
Qed.
Lemma decoder_call_site:decoder_entry_arenas input_call.
Proof.
intros F s u M P R;destruct(reach_first _ _ _ _ R) as[(_ & ->)|(q & z & Edge & Tail)];[exact P|].
inversion Edge;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ decoder_only_main _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail) end.
- exfalso;lazymatch type of Tail with reached ?b ?en _ _=>pose proof(excluded_reach _ _ decoder_only_main b en input_call _ (child_code _ _ _ _ (proj1 M) Edge) eq_refl Tail) as Bad;discriminate Bad end.
Qed.
Lemma decoder_path_seq a b:@decoder_entry_arenas a ->(forall F,@arena_effect F a) ->decoder_entry_arenas b ->decoder_entry_arenas(Seq a b).
Proof.
intros L Keep R F s u M P Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;[eapply L;eassumption|].
match goal with E:evaluate(a,_)=_|-_=>exact(R F _ u (mapped_preserved _ _ _ _ E M)(Keep F _ _ _ M P E Logic.I) Tail) end.
Qed.
Lemma decoder_path_last a b:decoder_entry_arenas a ->excludes_site decode_mark outside_main b=true ->decoder_entry_arenas(Seq a b).
Proof.
intros L Ex F s u M P Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
assert(Cz:code z=guest_table) by(eapply child_code;[exact(proj1 M)|exact Edge]).
inversion Edge;subst;[eapply L;eassumption|];pose proof(excluded_reach _ _ decoder_only_main _ _ input_call _ Cz Ex Tail) as Bad;discriminate Bad.
Qed.
Lemma decoder_path_dec k sh e p:decoder_entry_arenas p ->decoder_entry_arenas(Dec k sh e p).
Proof.
intros Next F s u M P Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u M P Tail) end.
Qed.
Lemma decoder_path_alloc k sh args q:decoder_entry_arenas q ->decoder_entry_arenas(DecCall k sh(strlit "alloc")args q).
Proof.
intros Next F s u M P Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(p & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ decoder_only_main _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail) end.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _) end;rewrite(proj1 M) in L.
match goal with E:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>lazymatch type of Tail with reached _ ?bound _ _=>
exact(Next F bound u (mapped_preserved _ en _ _ E M) (alloc_arena_call _ _ _ _ L (dec_clock s) mid _ M P E) Tail) end end.
Qed.
Lemma main_input_arenas:decoder_entry_arenas after_mem_init.
Proof.
unfold after_mem_init,main_body;cbn [guestFn_main body].
repeat first[apply decoder_path_last;[exact decoder_call_site|vm_compute;reflexivity]
|apply decoder_path_dec|apply decoder_path_alloc|apply decoder_path_seq;[apply decoder_excluded;vm_compute;reflexivity|intro F;apply(arena_check_sound _ checkpoint_env_sound);vm_compute;reflexivity|]].
Qed.
Theorem installed_input_arenas {F}(start d:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start input_call d ->guest_arenas d.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with En:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>change(reached(Seq first_initializer after_mem_init)en input_call d) in Tail;
destruct(skip_before_decode first_initializer after_mem_init en d input_call (proj1 M) eq_refl eq_refl Tail) as(a & Init & Rest);
exact(main_input_arenas F a d (mapped_preserved _ en _ _ Init M)(first_initializer_arenas en a M Base Init) Rest) end.
Qed.
End Qzbee.

Module Qzbef.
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
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz634.
Theorem decoder_permanent_sponge {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
decode_mark p=true ->reached Qz15.entry_call s p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_decode first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_decode sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_decode sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
split;[exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)|].
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ decode_mark ltac:(vm_compute;reflexivity) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qzbef.

Module Qzbf0.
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
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef.
Import Qz5f0 Qz1e2 Qz432 Qz5d7 Qz5d6.
Import Qz633 Qz634.
Import Qz462 Qz45c Qz1f1 Qz45b Qzed Qz45f Qz14 Qzaf Qzc1 Qz1dd Qz509 Qze.
Import Qzbee Qzbef Qz350 Qz428 Qz45d Qz45e Qz257 Qz675 Qz2ef.
Definition hash_marker:=invokes_name(strlit "htr_new_payload_request").
Example payload_hash_unique_call:forallb(excluded_entry hash_marker outside_main)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hash_prefix_arenas {F}(c h:state 64 F):mapped c ->guest_arenas c ->reached after_decode c payload_hash_call h ->guest_arenas h.
Proof.
intros M A R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(q & z & E & Tail)];[discriminate Bad|].
unfold after_decode in E;inversion E;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ payload_hash_unique_call _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ payload_hash_unique_call _ en _ _ (proj1 M) Ex Tail) as Bad;discriminate Bad end.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _) end;rewrite(proj1 M) in L.
match goal with Call:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>pose proof(alloc_arena_call _ _ _ _ L (dec_clock c) mid _ M A Call) as Az;pose proof(mapped_preserved _ en _ _ Call M) as Mz end.
destruct(reach_first _ _ _ _ Tail) as[(Bad & _)|(q & v & Step & More)];[discriminate Bad|].
inversion Step;subst.
+ destruct(reach_first _ _ _ _ More) as[(_ & <-)|(pc2 & u2 & Edge & Later)];[exact Az|].
inversion Edge;subst.
match goal with H:Qz1d0.entry_call ?source _ _ _ _ _|-_=>pose proof(excluded_body _ _ payload_hash_unique_call source _ _ _ _ _ (proj1 Mz) H eq_refl) as Ex end.
lazymatch type of Later with reached _ ?en _ _=>pose proof(excluded_reach _ _ payload_hash_unique_call _ en _ _ (proj1 Mz) Ex Later) as Bad;discriminate Bad end.
+ assert(Cv:code v=guest_table) by(lazymatch type of Step with child_run ?src ?st ?dst ?v=>exact(child_code src st dst v (proj1 Mz) Step) end).
pose proof(excluded_reach _ _ payload_hash_unique_call verify_call v payload_hash_call h Cv eq_refl More) as Bad;discriminate Bad.
Qed.
Local Opaque guestAst guest_table evaluate functions.
Lemma input_hash_key {F}(d c h t:state 64 F) key:
mapped d ->evaluate(input_call,d)=(None,c) ->reached after_decode c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
scratch_key_table key=true ->keeps_key key after_keccak_init input_call=true ->keeps_key key after_keccak_init after_decode=true ->
keeps_key key after_keccak_init payload_hash_call=true ->FLOOKUP(globals t)key=FLOOKUP(globals d)key.
Proof.
intros Md Dec Path Hash T Q1 Q2 Q3;pose proof(mapped_preserved _ _ _ _ Dec Md) as Mc;pose proof(path_mapped _ _ _ _ Mc Path) as Mh.
exact(eq_trans (run_keeps_key key after_keccak_init T (payload_hash_call,h) (proj1 Mh) Q3 _ _ Hash) (eq_trans (proj2(reached_keeps_key key after_keccak_init T after_decode c payload_hash_call h (proj1 Mc) Q2 Path)) (run_keeps_key key after_keccak_init T (input_call,d) (proj1 Md) Q1 _ _ Dec))).
Qed.
Example input_hash_key_checks:forallb(fun k=>keeps_key k after_keccak_init input_call &&keeps_key k after_keccak_init after_decode &&keeps_key k after_keccak_init payload_hash_call)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma inherited_sponge_layout {F}(d c h t:state 64 F) st pad frontier:
mapped d ->evaluate(input_call,d)=(None,c) ->reached after_decode c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
keccak_scratch_layout d st pad frontier ->keccak_scratch_layout t st pad frontier.
Proof.
intros Md Dec Path Hash (St & Pad & Layout);pose proof(mapped_preserved _ _ _ _ Dec Md) as Mc;pose proof(path_mapped _ _ _ _ Mc Path) as Mh.
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ss & Sp).
assert(L:forall key,scratch_key_table key=true ->In key(map strlit ["keccak_st";"keccak_pad"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals d)key).
{ intros key T Incl;pose proof((proj1(forallb_forall _ _) input_hash_key_checks) key Incl) as Q;apply andb_true_iff in Q as(Q & C);apply andb_true_iff in Q as(A & B).
exact(input_hash_key d c h t key Md Dec Path Hash T A B C). }
split;[exact(eq_trans(L (strlit "keccak_st") Ss ltac:(cbn;auto)) St)|];split;[exact(eq_trans(L (strlit "keccak_pad") Sp ltac:(cbn;auto)) Pad)|exact Layout].
Qed.
Theorem decoded_hash_workspace {F}(start d c h t:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start input_call d ->
evaluate(input_call,d)=(None,c) ->reached after_decode c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
heap_ptr_at d base ->guest_arenas t /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\
w2n sponge_frontier<=w2n base<=w2n heap_limit.
Proof.
intros M Base Site Dec Path Hash Hp;pose proof(path_mapped _ _ _ _ M Site) as Md.
pose proof(mapped_preserved _ _ _ _ Dec Md) as Mc;pose proof(path_mapped _ _ _ _ Mc Path) as Mh.
pose proof(installed_input_arenas start d M Base Site) as Ad.
pose proof(Qz45f.decoded_arenas d c Md Ad Dec) as Ac.
pose proof(hash_prefix_arenas _ _ Mc Ac Path) as Ah.
split;[exact(arena_check_sound _ checkpoint_env_sound payload_hash_call ltac:(change(checkpoint_env(strlit "htr_new_payload_request")=true);apply(proj1(forallb_forall _ _) checkpoint_members);cbn [checkpoint_routines map List.In];tauto) h t None Mh Ah Hash Logic.I)|].
destruct(decoder_permanent_sponge start d input_call M Base eq_refl Site) as((St & Pad & Layout) & hp & Ptr & Low & Cap).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-;split;[|auto].
apply(inherited_sponge_layout d c h t _ _ _ Md Dec Path Hash);unfold keccak_scratch_layout;auto.
Qed.
End Qzbf0.

Module Qzbf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb0 Qz1d1 Qz1d0 Qz99.
Import Qz9b3 Qzc4 Qz9d Qz9c Qz1d4.
Definition witness_binding name:=match find_binding name(function_body guestFn_decode_stateless_input) with
|Some b=>b|None=>panLang.Skip end.
Definition list_arguments (p:prog 64):=match p with DecCall _ _ _ args _=>args|_=>[] end.
Definition after_list_stores (p:prog 64):=match p with DecCall _ _ _ _ (Seq _ (Seq _ b))=>b|_=>panLang.Skip end.
Definition list_field name idx off:=panLang.Store(increment(strlit "si")(n2w off))(RField idx(Var Local name)).
Definition list_write name off args tail:=DecCall name (Comb[One;One])(strlit "decode_bytes_list")args
(Seq(list_field name 0 off)(Seq(list_field name 1 (off+8))tail)).
Lemma witness_list_count_frame {F} root(start s t:state 64 F) name off args tail si ret (Gprop:fmap varname(v 64)->Prop):
(forall (entry z:state 64 F) val,code entry=guest_table ->memaddrs entry=memaddrs s ->Gprop(globals entry) ->
evaluate(function_body guestFn_decode_bytes_list,entry)=(Some(panSem.Return val),z) ->Gprop(globals z)) ->
Gprop(globals s) ->name<>strlit "si" ->code s=guest_table ->has_word s(strlit "si")si ->
reached root start(list_write name off args tail)s ->
evaluate(list_write name off args tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory u(si+n2w(off+8))%w=panSem.Word(n2w n) /\2*n+2<dimword 64 /\Gprop(globals u) /\has_word u(strlit "si")si /\memory t=memory last /\n<1073741824.
Proof.
intros Keep Init Ne C Si Path E;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Path E) as(vs & b & ls & rt & val & z & last & Args & Look & Visit & Call & Cont & Body).
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(function_body guestFn_decode_bytes_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(resolved_split_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst b.
destruct(decoded_witness_row_count (set_locals ls(dec_clock s)) z val C Call) as(a & n & -> & Small).
assert(Fit:2*n+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Body) as(mid & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(u & Second & Tail).
destruct(store_keeps_bindings _ _ _ _ First) as(L & G).
assert(P:has_word mid(strlit "si")si) by(unfold has_word;rewrite L;apply bind_other;assumption).
assert(V:FLOOKUP(locals mid)name=Some(panSem.RStruct[a;ValWord(n2w n)])) by(rewrite L;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Q:eval mid(RField 1(Var Local name))=Some(ValWord(n2w n))) by(cbn [eval];rewrite V;reflexivity).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) P) Q Second) as(_ & Saved & _).
destruct(store_keeps_bindings _ _ _ _ Second) as(L2 & G2).
assert(Gu:Gprop(globals u)) by(rewrite G2,G;exact(Keep (set_locals ls(dec_clock s)) z _ C eq_refl Init Call)).
assert(Siu:has_word u(strlit "si")si) by(unfold has_word;rewrite L2;exact P).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs2 & b2 & ls2 & rt2 & val2 & z2 & last2 & A2 & Lk & C2 & B2 & ->).
rewrite Args in A2;injection A2 as <-;rewrite C,Look in Lk;injection Lk as Be Le Re;subst b2 ls2 rt2.
change(evaluate(function_body guestFn_decode_bytes_list,set_locals ls(dec_clock s))=(Some(panSem.Return val2),z2)) in C2;rewrite Call in C2;injection C2 as <- <-;unfold bound in Body;rewrite Body in B2;injection B2 as <-.
exists u,last,n;split;[eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)]|repeat first [assumption|split|reflexivity]].
Qed.


Example witness_store_sites:
witness_binding(strlit "st0")=list_write(strlit "st0")40(list_arguments(witness_binding(strlit "st0")))(after_list_stores(witness_binding(strlit "st0"))) /\
witness_binding(strlit "cd")=list_write(strlit "cd")56(list_arguments(witness_binding(strlit "cd")))(after_list_stores(witness_binding(strlit "cd"))).
Proof. split;reflexivity. Qed.
End Qzbf1.

Module Qzbf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb0 Qz1d1 Qz1d0 Qz99.
Import Qz9b3 Qzc4 Qz9d Qz9c Qz1d4.
Import Qzbf1 Qz61c Qz623 Qz61d Qz621 Qz622 Qz618 Qz619 Qz432 Qz382 Qzaf Qzed Qz1e Qz15 Qz2ef Qz258 Qz257 Qz96.
Definition preserved_witness_globals floor (scratch:word 64) gs:=allocated_through floor gs /\FLOOKUP gs(strlit "ssz_offs")=Some(ValWord scratch).
Lemma witness_decoder_globals {F} floor scratch (s t:state 64 F) ret:
mapped s ->preserved_witness_globals floor scratch(globals s) ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
preserved_witness_globals floor scratch(globals t).
Proof.
intros M (Floor & Sc) Call;split.
- pose proof(credit_check_sound (F:=F) _ (unrelated_heap_floor floor) _ (decoder_heap_sound floor)
(function_body guestFn_decode_bytes_list) ltac:(vm_compute;reflexivity)) as K.
exact(K s t _ M Floor Call Logic.I).
- rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6)
(function_body guestFn_decode_bytes_list) eq_refl s t _ (proj1 M) Call);exact Sc.
Qed.
Lemma later_witness_stores first name:
(first=56 /\name=strlit "st0") \/ (first=72 /\name=strlit "cd") ->
input_tail_frame first [] (after_list_stores(witness_binding name)).
Proof. intros[(-> & ->)|(-> & ->)];verify_input_tail. Qed.
Theorem returned_record_count {F}(start s t:state 64 F) name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->reached Qz15.entry_call start(witness_binding name)s ->has_word s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
preserved_witness_globals(w2n si+off+16)scratch(globals s) ->
evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M At P Fits Low G E;pose proof(path_mapped _ _ _ _ M At) as Ms.
assert(Shape:witness_binding name=list_write name off(list_arguments(witness_binding name))(after_list_stores(witness_binding name)))
by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
rewrite Shape in At,E.
destruct(witness_list_count_frame Qz15.entry_call start s t name off (list_arguments(witness_binding name))(after_list_stores(witness_binding name)) si ret (preserved_witness_globals(w2n si+off+16)scratch)
ltac:(intros en z val C Dom;apply witness_decoder_globals;split;[exact C|rewrite Dom;apply Ms])
G ltac:(destruct Choice as[(-> & _)|(-> & _)];discriminate) (proj1 Ms) P At E)
as(u & last & n & R & Tail & Cell & Small & (Floor & Scratch) & Si & End & Width).
set(a:=(si+n2w(off+8))%w) in *.
assert(A:w2n a=w2n si+(off+8)) by(unfold a;apply frame_slot_offset;destruct Choice as[(_ & ->)|(_ & ->)];lia).
assert(Frame:input_tail_frame (off+16) [] (after_list_stores(witness_binding name))) by
(apply later_witness_stores;destruct Choice as[(-> & ->)|(-> & ->)];auto).
exists n;split;[|exact Width];rewrite End.
rewrite(Frame F start u last si a scratch ret M R);[exact Cell| |exact Fits|lia|left;lia|exact Tail].
split;[exact Si|];split;[intros k sh Bad;discriminate Bad|];split;[exact Scratch|replace(w2n a+8) with (w2n si+off+16) by lia;exact Floor].
Qed.
End Qzbf2.

Module Qzbf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb0 Qz1d1 Qz1d0 Qz99.
Import Qz9b3 Qzc4 Qz9d Qz9c Qz1d4.
Import Qzbf1 Qz61c Qz623 Qz61d Qz621 Qz622 Qz618 Qz619 Qz432 Qz382 Qzaf Qzed Qz1e Qz15 Qz2ef Qz258 Qz257 Qz96.
Import Qzbf2 Qz60d Qz2e3 Qz311 Qz24e.
Definition witness_list_mark name (p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=name)|_=>false end.
Theorem witness_prefix_count {F}(start s t:state 64 F) p name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
prefix_target(witness_list_mark name)[strlit "si"] p=Some(witness_binding name) ->
arena_check decoder_heap_table (before_mark(witness_list_mark name)p)=true ->
call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(witness_list_mark name)p)=true ->
mapped start ->reached Qz15.entry_call start p s ->has_word s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
preserved_witness_globals(w2n si+off+16)scratch(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice P Credit Safe M At Si Fits Low (Floor & Sc) E.
destruct(checked_prefix_path _ _ _ _ P _ _ _ _ _ At E) as(b & last & Path & R & Slots & Body).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Gl).
pose proof(path_mapped _ _ _ _ M At) as Ms.
set(prefix:=before_mark(witness_list_mark name)p) in *.
pose proof(credit_check_sound _ (unrelated_heap_floor _) _ (decoder_heap_sound _) prefix Credit s pre _ Ms Floor Cut Logic.I) as Bound.
pose proof(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) prefix Safe s pre _ (proj1 Ms) Cut) as CC.
pose proof(f_equal snd Gl) as G;change(globals pre=globals b) in G.
destruct(returned_record_count start b last name off si scratch ret Choice M R
ltac:(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Si) Fits Low ltac:(split;rewrite <-G;[exact Bound|rewrite CC;exact Sc]) Body) as(n & Cell & Small).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body) as(z & Out & Keep);rewrite E in Out;injection Out as <-.
exists n;split;[rewrite(f_equal fst Keep:memory t=memory last);exact Cell|exact Small].
Qed.
End Qzbf3.

Module Qzbf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb0 Qz1d1 Qz1d0 Qz99.
Import Qz9b3 Qzc4 Qz9d Qz9c Qz1d4.
Import Qzbf1 Qz61c Qz623 Qz61d Qz621 Qz622 Qz618 Qz619 Qz432 Qz382 Qzaf Qzed Qz1e Qz15 Qz2ef Qz258 Qz257 Qz96.
Import Qzbf2 Qz60d Qz2e3 Qz311 Qz24e.
Import Qzbf3 Qz610.
Theorem request_declarations_witness_count {F}(start s t:state 64 F) name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->reached Qz15.entry_call start request_payload_declarations s ->has_word s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
preserved_witness_globals(w2n si+off+16)scratch(globals s) ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice;apply(witness_prefix_count start s t request_payload_declarations name off si scratch ret Choice);
destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End Qzbf4.

Module Qzbf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb0 Qz1d1 Qz1d0 Qz99.
Import Qz9b3 Qzc4 Qz9d Qz9c Qz1d4.
Import Qzbf1 Qz61c Qz623 Qz61d Qz621 Qz622 Qz618 Qz619 Qz432 Qz382 Qzaf Qzed Qz1e Qz15 Qz2ef Qz258 Qz257 Qz96.
Import Qzbf2 Qz60d Qz2e3 Qz311 Qz24e.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qz1a0 Qz26 Qzbf4 Qzbf3 Qz63c Qz6c0 Qz610 Qz19 Qz9b Qz1e Qz14 Qz20e Qz20f Qz247 Qz246 Qz632.
Theorem witness_count_from_request input start final base scratch name off:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->request_decoder_view input start final base scratch ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists n,memory final(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M (b & z & len & ret & At & E & Last & Np & Len & Si & Sc & H & Room & Away & Sep & Fit & Bytes) si.
fold si in At,E,Last,Np,Len,Si,Sc,H,Room,Away,Sep,Fit,Bytes;set(pl:=heap_next si(n2w 96)) in H,Sep,Fit;rewrite Last.
apply(request_declarations_witness_count start b z name off si scratch ret Choice M).
- exact At.
- exact Si.
- change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia.
- destruct Choice as[(_ & ->)|(_ & ->)];lia.
- split;[exists pl;split;[exact H|destruct Choice as[(_ & ->)|(_ & ->)];lia]|exact Sc].
- exact E.
Qed.
Local Opaque guestAst evaluate_decls.
Theorem installed_witness_count input ctxt s0 k s t base name off:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->heap_ptr_at s base ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice D At E Hp;destruct(installed_decoder_bytes input ctxt s0 k s t D At E) as(b & scratch & Hb & Bytes).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(decoded_request_view input (set_clock k s0) t base scratch M Bytes) as(_ & View).
exact(witness_count_from_request input _ t base scratch name off Choice M View).
Qed.
End Qzbf5.

Module Qzbf6.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzba4 Qz6a7 Qz6b7 Qz6bb Qz6ba Qz9c Qz9d.
Lemma indexed_descriptor_frame {F}(s t:state 64 F)arr h n:w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
raw_descriptor_values s arr h n ->raw_descriptor_values t arr h n.
Proof.
intros Fit Keep Values j J;destruct(Values j J)as(p & l & A & B & V).
assert(X:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply frame_slot_offset;lia).
assert(Y:w2n(tx_length_cell arr j)=w2n arr+(16*j+8))by(unfold tx_length_cell;apply frame_slot_offset;lia).
exists p,l;split;[rewrite Keep;[exact A|lia|lia]|split;[rewrite Keep;[exact B|lia|lia]|exact V]].
Qed.
Theorem payload_transaction_values {F}(s t:state 64 F) pl arr h n out:has_word s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(split_answer arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->raw_descriptor_values s arr h n ->
evaluate(payload_split_tail,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\raw_descriptor_values u arr h n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(payload_nwd_call,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Save & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Save) as(Lu & Gu).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr)) by(cbn [eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n))) by(cbn [eval loc];rewrite Lb,Tx;reflexivity).
destruct(stored_word s b _ _ _ _ (increment_eval s (strlit "pl") pl (n2w 32) P) F0 Put) as(_ & W0 & R0).
destruct(stored_word b u _ _ _ _ (increment_eval b (strlit "pl") pl (n2w 40) Pb) F1 Save) as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
destruct(N.eq_dec n 0)as[->|Nonzero];[intros j J;lia|].
apply(indexed_descriptor_frame s u arr h n Span);[|exact Sizes].
intros a Low High;apply Frame;intro Eq;subst a;rewrite frame_slot_offset in Low by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qzbf6.

Module Qzbf7.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qz606 Qz5fd Qz6ba Qzba4 Qzba3 Qz6b9 Qz5fc Qz601 Qz432 Qz1d0 Qz1a0 Qz6b7.
Theorem payload_split_indexed_values {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\raw_descriptor_values b arr hp n /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached Qz15.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz1d0.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_indexed_values en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B ltac:(lia) ltac:(lia) Call) as(arr & n & -> & Small & Sizes & Where & Heap) end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached Qz15.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qzbf7.

Module Qzbf8.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzbf6 Qzba4 Qzbf7 Qz6ba Qz606 Qz6bb Qz8fb Qz6a7 Qz1a0 Qz432 Qz6b7.
Theorem returned_split_indexed_values {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->w2n sponge_frontier<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\heap_ptr_at t top /\w2n arr+16*n<=w2n top<=w2n heap_limit /\raw_descriptor_values t arr hp n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(payload_split_indexed_values s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & Values & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:has_word b(strlit "pl")pl)by(unfold has_word;rewrite Local by discriminate;exact P).
destruct(payload_transaction_values b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia) Values Body)
as(u & Ptr & Cnt & V & _ & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w)by(intros k w Ne;unfold has_word;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=guest_table)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(payload_withdrawal_result u last pl len bal wd out C (Inherit (strlit "pl") pl ltac:(discriminate) P)(Inherit (strlit "len") len ltac:(discriminate) L)
(Inherit (strlit "o_bal") bal ltac:(discriminate) B)(Inherit (strlit "o_wd") wd ltac:(discriminate) W) Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite frame_slot_offset by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite frame_slot_offset by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(indexed_descriptor_frame u t arr hp n ltac:(pose proof(w2n_lt top);lia));[|exact V].
intros a A Z;rewrite <-Mem,Keep;[reflexivity|right;specialize(Sep ltac:(lia));lia].
Qed.
End Qzbf8.

Module Qzbf9.
Import Qz7b6.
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
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Import Qz3b0 Qz7c4 Qz402 Qz3d8 Qz2c0.
Import Qz7c5 Qz3d6.
Lemma from_bounded_fields {F} cmd lo hi a:@bounded_fields F cmd lo hi ->a+hi+56<dimword 64 ->
@anchored_cursor F cmd a (a+hi).
Proof.
intros H Room s t base top p M P Pos Hp Range E;set(off:=w2n p-w2n base).
assert(Sum:w2n base+off=w2n p) by (unfold off;lia).
assert(Ptr:(base+n2w off)%w=p) by (rewrite <-(n2w_w2n base) at 1;rewrite word_add_n2w,Sum,n2w_w2n;reflexivity).
assert(Inputs:field_inputs s base top off) by (split;[apply M|split;[rewrite Ptr;exact P|auto]]).
destruct(H s t base top off Inputs ltac:(lia) E) as (j & Bound & Q & G & Mem).
exists(base+n2w j)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|auto]].
Qed.
Lemma anchored_recipient {F} a:a+21+56<dimword 64 ->@anchored_cursor F (Seq put_recipient cursor_advance) a (a+21).
Proof.
intro Room;apply(from_bounded_fields _ 1);[|exact Room].
intros s t base top offset I Fit E;destruct(seq_done _ _ _ _ E) as (u & C & A);exact(recipient_frame_pair _ _ _ _ _ _ I Fit C A).
Qed.
Lemma anchored_calldata {F}:@anchored_cursor F (Seq put_calldata cursor_advance)(w2n heap_limit+181)(heapEnd+31).
Proof.
apply anchor_field_cursor;intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(tx_field 192)) as [src|] in Args;[|discriminate Args];destruct(eval s(tx_field 200)) as [num|] eqn:Nn in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ Nn) as (len & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn':has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:w2n heap_limit+512<heapEnd /\heapEnd+512<dimword 64) by (split;vm_compute;reflexivity).
destruct(completed_bytes_output entry z p len val M D Nn' ltac:(lia) Run) as (k & Bound & End & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & G' & Mc).
unfold string_frontier in End;exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans G' G)|intros addr H;rewrite Mc;apply Mem;left;exact H]]].
Qed.
Definition all_encoder_fields:=match encoding_writes with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ q)))=>q|_=>Skip end.
Theorem encoder_fields_frame {F}:@encoder_tail F all_encoder_fields (w2n heap_limit+10).
Proof.
apply(prepend_ordinary chain_word _ _ (w2n heap_limit+19));[reflexivity|reflexivity|apply anchored_optional;[lia|apply anchored_word;vm_compute;reflexivity]|].
apply(prepend_pair (put_scalar _) _ _ (w2n heap_limit+52));[reflexivity|reflexivity|apply anchored_scalar;vm_compute;reflexivity|].
apply(prepend_ordinary fee_fields _ _ (w2n heap_limit+118));[reflexivity|reflexivity|apply(from_bounded_fields _ 1 66 (w2n heap_limit+52) fee_field_bounds);vm_compute;reflexivity|].
apply(prepend_pair gas_limit_field _ _ (w2n heap_limit+127));[reflexivity|reflexivity|apply anchored_word;vm_compute;reflexivity|].
apply(prepend_pair put_recipient _ _ (w2n heap_limit+148));[reflexivity|reflexivity|apply anchored_recipient;vm_compute;reflexivity|].
apply(prepend_pair (put_scalar _) _ _ (w2n heap_limit+181));[reflexivity|reflexivity|apply anchored_scalar;vm_compute;reflexivity|].
apply(prepend_pair put_calldata _ _ (heapEnd+31));[reflexivity|reflexivity|apply anchored_calldata|apply encoder_after_calldata].
Qed.

Theorem encoding_writes_result {F} (s t:state 64 F) base top ret:
mapped s ->has_word s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(encoding_writes,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->encoded_transaction_result base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros M Buf Hp Range E;destruct(returned_decl _ _ _ _ _ _ _ E) as (body & u & B & R1 & ->).
change(eval s(increment(strlit "buf")(n2w 10))=Some body) in B;rewrite(increment_eval _ _ _ _ Buf) in B;injection B as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (ptr & v & V & R2 & ->);cbn [eval set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ R2) as (tag & z & _ & R3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R3) as (w & last & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(B:has_word first(strlit "body")(base+n2w 10)%w /\has_word first(strlit "p")(base+n2w 10)%w) by
(unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
assert(Room:w2n heap_limit+10<dimword 64) by (vm_compute;reflexivity).
destruct(encoder_fields_frame first last base top _ ret M (proj1 B)(proj2 B) ltac:(rewrite frame_slot_offset by lia;lia) Hp Range Tail)as[Result Frame].
split;[intros Low;apply Result;[exact Low|rewrite frame_slot_offset by lia;lia]|exact Frame].
Qed.

Theorem encoding_writes_frame {F} (s t:state 64 F) base top ret:
mapped s ->has_word s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(encoding_writes,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof. intros M B H Range E;exact(proj2(encoding_writes_result s t base top ret M B H Range E)). Qed.
End Qzbf9.

Module Qzbfa.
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
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Import Qz3b0 Qz7c4 Qz402 Qz3d8 Qz2c0.
Import Qz7c5 Qz3d6.
Import Qzbf9 Qzd7 Qz3be Qzaf Qz3ce Qzed Qz1d1 Qz1e2 Qz1e3.
Import Qz1a0 Qz2e9.
Theorem generic_encoder_heap_frame {F} (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n heap_limit /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite encoding_allocation_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(function_body guestFn_tx_encode_bound,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
pose proof(encoding_bound_read_only (set_locals ls(dec_clock s)) mid _ (proj1 M) Bound) as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(P:heap_ptr_at staged hp) by (unfold heap_ptr_at;unfold staged;cbn [set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Bound M).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms) in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as(size & V & Arg & ->).
destruct(heap_alloc_return (set_locals params(dec_clock staged)) z size value (proj1 Ms) Arg Alloc)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals staged)(strlit "heap_ptr")=Some(ValWord base)) in At;unfold heap_ptr_at in P;rewrite P in At;injection At as <-.
specialize(Room Ok).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by (unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf) by exact(mapped_preserved _ _ _ _ Alloc Ms).
assert(Pz:heap_ptr_at buf (heap_next hp size)) by(unfold heap_ptr_at;change(globals buf) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity).
destruct(encoding_writes_frame buf end_ hp (heap_next hp size) ret Mb Buf Pz ltac:(lia) Body) as (G & Keep).
exists(heap_next hp size);split;[change(globals end_=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp size)));rewrite G;change(globals buf) with(globals z);rewrite Glob;change(globals (set_locals params(dec_clock staged))) with(globals mid);rewrite(f_equal snd MG:globals mid=globals s);reflexivity|split;[lia|]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem transaction_encoder_heap_frame {F} (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n heap_limit /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn [function_body guestFn_encode_transaction body evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(encoding_program,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(encoding_program,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exact(generic_encoder_heap_frame (set_locals ls(dec_clock s)) u hp ret M Ptr Ok Run).
Qed.
End Qzbfa.

Module Qzbfb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz12c Qz849 Qz848 Qz89e Qz1a0 Qz9b Qzc4 Qz9c Qz96 Qz1e Qzbfa Qzd Qzf.
Open Scope N_scope.

Import alignment.
Lemma records_in_interval {F}(s t:state 64 F) base lo hi rows:
memaddrs t=memaddrs s ->w2n base<=w2n lo ->
(forall r,List.In r rows ->w2n base+record_offset r+8<=w2n hi) ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->
records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Dom;revert lo;induction rows as[|r rs IH];intros lo Lo Fields Cells Rows;[exact Rows|].
destruct Rows as(tab & stop & Begin & [Slot [Range Layout]] & End & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact End|apply(IH stop);[lia|intros f InF;apply Fields;now right|exact Cells|exact Tail]]]].
split;[destruct Slot as[D C];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Cells;[exact C|pose proof(Fields r (or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hi);lia);lia|pose proof(Fields r (or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hi);lia);lia]]|split;[exact Range|]].
apply(empty_header_transport s t stop stop tab _ _ _ Layout (N.le_refl _) Dom);intros off H;unfold gas_cell;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia.
Qed.

Definition initialized_tx_record {F}(s:state 64 F) base stop hp:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) /\heap_ptr_at s hp /\
w2n base+72<=w2n stop /\w2n stop<=w2n hp<=w2n heap_limit /\
records_in_order s base (heap_next base(n2w 72)) stop tx_rows.

Lemma initialized_record_transfer {F}(s t:state 64 F) base stop hp next:
initialized_tx_record s base stop hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
initialized_tx_record t base stop next.
Proof.
intros(Ts & Hp & Begin & R & Rows) Dom G Next Limit Keep.
split;[rewrite G;exact Ts|split;[exact Next|split;[exact Begin|split;[lia|]]]].
apply(records_in_interval s t _ _ _ _ Dom);[| |intros a Lo L;apply Keep;lia|exact Rows].
{ unfold heap_next;rewrite w2n_align;change(w2n base<=w2n((base+n2w 79)%w)/8*8);rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;change(w2n heap_limit) with 2952790016 in R;lia);lia. }
intros r InR;assert(B:record_offset r+8<=72).
{ unfold tx_rows in InR;cbn [List.In] in InR;repeat destruct InR as[<-|InR];try contradiction;vm_compute;discriminate. }
lia.
Qed.
Theorem encoded_tx_record {F}(s t:state 64 F) base stop hp ret:
mapped s ->initialized_tx_record s base stop hp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,initialized_tx_record t base stop next.
Proof.
intros M R Run;pose proof R as(_ & Ptr & _ & Limit & _).
destruct(transaction_encoder_heap_frame s t hp ret M Ptr (proj2 Limit) Run) as(next & G & Range & Keep).
exists next;apply(initialized_record_transfer s t _ _ hp _ R (proj1(evaluate_invariants _ _ _ _ Run)));[rewrite G,FLOOKUP_UPDATE;reflexivity|unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Range|intros a _ L;exact(Keep a L)].
Qed.
End Qzbfb.

Module Qzbfc.
Import Qz7b6.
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
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Import Qz3b0 Qz7c4 Qz402 Qz3d8 Qz2c0.
Import Qz7c5 Qz3d6.
Import Qzbf9 Qzd7 Qz3be Qzaf Qz3ce Qzed Qz1d1 Qz1e2 Qz1e3.
Theorem generic_encoding_result {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->encoded_transaction_result hp ret) /\
(exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite encoding_allocation_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(function_body guestFn_tx_encode_bound,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
pose proof(encoding_bound_read_only (set_locals ls(dec_clock s)) mid _ (proj1 M) Bound) as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(P:arena_pointers staged hp fp sp) by (unfold arena_pointers;unfold staged;cbn [set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Bound M).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms) in Look;pose proof Look as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as [_ Types];apply bool_decide_spec in Types.
inversion Types as [|? a ? rest Shape Tail];subst;clear Types;inversion Tail;subst;clear Tail.
destruct a as [[size]| |];try discriminate Shape.
destruct(alloc_array_call _ _ _ _ (dec_clock staged) z hp fp sp value (proj1 Ms) P Ok Look Alloc) as (-> & Fit & Pz & Oz & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by (unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf) by exact(mapped_preserved _ _ _ _ Alloc Ms).
destruct(encoding_writes_result buf end_ hp (heap_next hp size) ret Mb Buf (proj1 Pz) ltac:(pose proof(proj1(proj2 Oz));split;[lia|assumption]) Body) as (Result & G & Keep);split;[exact Result|].
exists(heap_next hp size);split;[change(arena_pointers end_ (heap_next hp size) fp sp);unfold arena_pointers;rewrite G;exact Pz|split;[exact Oz|split;[lia|]]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem generic_encoding_frame {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(generic_encoding_result s t hp fp sp ret M Ptr Ok E)). Qed.
Theorem wrapper_encoding_result {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->encoded_transaction_result hp ret) /\
(exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn [function_body guestFn_encode_transaction body evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(encoding_program,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(encoding_program,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exact(generic_encoding_result (set_locals ls(dec_clock s)) u hp fp sp ret M Ptr Ok Run).
Qed.
Theorem wrapper_encoding_frame {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(wrapper_encoding_result s t hp fp sp ret M Ptr Ok E)). Qed.

Definition after_transaction_encoding:=match from_encoding with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz1d6.
Import ProtectedGlobal Qz258.
Lemma encoding_keeps_block_pointer {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_transaction).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
End Qzbfc.

Module Qzbfd.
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
Import Qz3cc Qz202 Qz3d5.
Definition descriptor_addr_expr := gas_addr(strlit "bo")24.
Definition descriptor_terms:list(exp 64) := [panLang.Load One descriptor_addr_expr;Panop Mul [Var Local(strlit "index");Const(n2w 16)]].
Definition descriptor_write (second:bool) : prog 64 :=
Store (Op asm.Add (if second then descriptor_terms++[Const(n2w 8)] else descriptor_terms))
(RField (if second then 1 else 0) (Var Local(strlit "enc"))).
Definition descriptor_tail := match from_encoding with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.





Lemma descriptor_write_address {F} (s:state 64 F) bo array idx (second:bool) :
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s (bo+n2w 24)%w ->
gas_cell s bo 24=panSem.Word array ->has_word s(strlit "index")idx ->
eval s (Op asm.Add (if second then descriptor_terms++[Const(n2w 8)] else descriptor_terms))=
Some(ValWord(if second then (slice_address array idx+n2w 8)%w else slice_address array idx)).
Proof.
intros B Dom Cell Ix;pose proof(read_stored_scalar s descriptor_addr_expr _ _ (gas_address_eval _ _ _ _ B) Dom Cell) as Read.
unfold descriptor_terms;remember (panLang.Load One descriptor_addr_expr) as ptr in *.
destruct second;cbn [List.app eval OPT_MMAP];rewrite Read,Ix.
- change (Some(ValWord(array+((idx*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((array+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change (Some(ValWord(array+((idx*n2w 16)+n2w 0))%w)=Some(ValWord(array+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.




Import Qzbfc.
End Qzbfd.

Module Qzbfe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzb5 Qz9d Qzbfb Qzbfd Qzbfc Qz3d5 Qz351 Qz1d0 Qz15 Qzb Qz96 Qz1a0 Qz12c Qz9b Qzd7 Qz99 Qz9c Qz3be Qz2ef Qz1e Qzf Qzd.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.








Lemma descriptor_stores_frame {F}(s u v:state 64 F) bo array i bytes len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word array ->has_word s(strlit "index")(n2w i) ->
(bo+n2w 24)%w<>slice_address array(n2w i) ->
FLOOKUP(locals s)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]) ->
evaluate(descriptor_write false,s)=(None,u) ->evaluate(descriptor_write true,u)=(None,v) ->
globals v=globals s /\memaddrs v=memaddrs s /\be v=be s /\
forall a,a<>slice_address array(n2w i) ->a<>(slice_address array(n2w i)+n2w 8)%w ->
memory v a=memory s a.
Proof.
intros Bo D Cell Id Sep Enc First Second.
pose proof(descriptor_write_address s bo array (n2w i) false Bo D Cell Id)as Addr.
assert(V0:eval s (RField 0(Var Local(strlit "enc")))=Some(ValWord bytes)) by(cbn [eval];rewrite Enc;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr V0 First) as (_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ First) as (Lu & Gu).
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)) by(rewrite Gu;exact Bo).
assert(Du:memaddrs u (bo+n2w 24)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ First));exact D).
assert(Cu:gas_cell u bo 24=panSem.Word array) by(unfold gas_cell;rewrite Keep by exact Sep;exact Cell).
assert(Iu:has_word u(strlit "index")(n2w i)) by(unfold has_word;rewrite Lu;exact Id).
pose proof(descriptor_write_address u bo array (n2w i) true Bu Du Cu Iu) as Addr2.
assert(V1:eval u (RField 1(Var Local(strlit "enc")))=Some(ValWord len)) by(cbn [eval];rewrite Lu,Enc;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr2 V1 Second) as (_ & _ & Keep2).
destruct(store_keeps_bindings _ _ _ _ Second) as (Lv & Gv).
destruct(evaluate_invariants _ _ _ _ First)as(Du' & _ & Bu' & _).
destruct(evaluate_invariants _ _ _ _ Second)as(Dv' & _ & Bv' & _).
split;[exact(eq_trans Gv Gu)|split;[exact(eq_trans Dv' Du')|split;[exact(eq_trans Bv' Bu')|]]].
intros a A B;rewrite Keep2,Keep by assumption;reflexivity.
Qed.
End Qzbfe.

Module Qzbff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import lemmas.
Import asm.
Import Qz1d1 Qz1d5 Qz6b4 Qz5fd Qz6a7 Qz96.
Definition transaction_spans (mem:word 64->word_lab 64)(arr p:word 64) limit n :=
forall j,j<n ->exists lo hi,lo<=hi<=limit /\
mem(arr+n2w(16*j))%w=panSem.Word(p+n2w lo)%w /\mem(tx_length_cell arr j)=panSem.Word(n2w(hi-lo)).
Lemma close_transaction_span {F}(s t:state 64 F) key high low arr p j hi lo limit:
has_word s(strlit "arr")arr ->has_word s key(n2w(j+1)) ->has_word s(strlit high)hi ->has_word s(strlit low)lo ->
w2n lo<=w2n hi<=limit ->w2n arr+16*(j+1)<=dimword 64 ->
transaction_spans(memory s)arr p limit j ->
memory s(arr+n2w(16*j))%w=panSem.Word(p+lo)%w ->
evaluate(panLang.Store(prior_length_address key)(Op Sub[loc high;loc low]),s)=(None,t) ->
transaction_spans(memory t)arr p limit(j+1).
Proof.
intros A J H L R Fit Old Open Run.
destruct(write_descriptor_length s t key high low arr j hi lo A J H L (proj1 R) Run)as(W & Frame).
intros k Bound;assert(Pointer:(arr+n2w(16*k))%w<>tx_length_cell arr j).
{ intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite Frame by exact Pointer.
destruct(N.eq_dec k j)as[->|Different].
- exists(w2n lo),(w2n hi);rewrite n2w_w2n;auto.
- destruct(Old k ltac:(lia))as(a & b & Size & P & Len);exists a,b;split;[exact Size|split;[exact P|]].
rewrite Frame;[exact Len|];intro Eq;apply(f_equal w2n)in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qzbff.
