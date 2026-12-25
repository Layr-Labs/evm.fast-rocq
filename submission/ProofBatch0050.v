From Candidate Require Import ProofBatch0049 ProofBatch0044 ProofBatch0007 ProofBatch0000 ProofBatch0004 ProofBatch0029 ProofBatch0036 ProofBatch0025 ProofBatch0045 ProofBatch0002 ProofBatch0028 ProofBatch0010 ProofBatch0026 ProofBatch0038 ProofBatch0005 ProofBatch0022 ProofBatch0003 ProofBatch0024 ProofBatch0034 ProofBatch0032 ProofBatch0027 ProofBatch0033 ProofBatch0006 ProofBatch0046 ProofBatch0042 ProofBatch0014 ProofBatch0037 ProofBatch0047 ProofBatch0040 ProofBatch0048 ProofBatch0021 ProofBatch0043 ProofBatch0023 ProofBatch0041 ProofBatch0020 ProofBatch0011 ProofBatch0039 ProofBatch0001 ProofBatch0012 ProofBatch0031 ProofBatch0019 ProofBatch0013 ProofBatch0015 ProofBatch0016 ProofBatch0017 ProofBatch0008 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Logic.FunctionalExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics Require ast.

Module Qzb80.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza92 Qza94 Qza33.
Import Qzb7e Qzb77 Qzb7f Qzb5b Qzb24 Qzaff.
Theorem tracked_typed_leaf_prefix `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size node arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_prefix s ->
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
unfold lookup_code in Look;rewrite Qz2d0.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__insert_into_leaf)s ->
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
change(reached Qz1e.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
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
End Qzb80.

Module Qzb81.
Import Qzb62.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.

Import Qzb53 Qzb54 Qzb24 Qzb21 Qzaff Qzb25 Qz973 Qz974 Qz378 Qz425 Qz440 Qz9b9 Qz159.
Import Qz2f5 Qza1 Qzb6d Qz8e1.
Import Parameters SourceSemantics.
Import alignment.
Import Qzb78 Qz909 Qz5ed Qz5ec Qz5eb Qzb5b Qz82c.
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
+ intros i B;unfold slot_at,Qz425.slot_address;rewrite W;[exact(Edges i B)|exact I|lia|rewrite K;change(32+i*8+8<=176);lia].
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
End Qzb81.

Module Qzb82.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza02 Qz9fa Qz891 Qzc3 Qz2cd Qz941 Qz2d2 Qz9bb.
Import Qza95 Qza33 Qza03.
Import Qzb80 Qzb81 Qzb77 Qzb5b Qzb24 Qzaff Qzb21.
Lemma tracked_assign_typed_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size arr count:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(call,s)=(None,t) ->exists r tag,has_word t dst r /\(r=node \/w2n hp<=w2n r) /\tracked_retained_typed_root s t h hp live kinds r tag arr count.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Data Range Descs Room E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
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
End Qzb82.

Module Qzb83.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza02 Qz9fa Qz891 Qzc3 Qz941 Qz2d2 Qz9bb.
Import Qza03 Qz9e1.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz976.
Import Qz997.
Import Qza04.
Import Qzb82 Qzb77 Qzb74 Qzb6b Qzb5b Qzb24 Qzaff.
Theorem tracked_typed_leaf_root_row `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->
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
reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(While descent_guard insert_row,s)=(None,t) ->tracked_typed_null_row_result t h arr count.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Data Range Descs Room E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(tracked_typed_leaf_root_row start (dec_clock s) u h hp live kinds node key len level ptr size arr count M B Site Nd Slot Pool In Kind Nz Buf Keys Data Range Descs Room Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.


Theorem tracked_typed_leaf_root_insertion `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len level ptr size arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.

Import Qzb53 Qz9b1 Qz973 Qzaff Qzb21 Qz9ac Qz930 Qz378 Qz440 Qz9ab Qz976.
Import Qzb67 Qz9b5.
Import Qz9b4 Qz9b3 Qz9af Qz9b9 Qzb24 Qzb54.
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
End Qzb84.

Module Qzb85.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9b3 Qz9ab Qz9ac.

Import Qz9f4 Qz9f3 Qz9f0 Qz9ef Qz9ea Qz8f3 Qz3ab.
Import Qz9f5 Qza1e Qz5d5.
Import Qzb66 Qzb53 Qzb54 Qzb67 Qzb69 Qzb6a Qzaff Qzb5b Qz9b9 Qzb24 Qz935.
Local Opaque guestAst guest_table evaluate.
Lemma structural_typed_handle {F}(s:state 64 F) h:typed_root_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
End Qzb85.

Module Qzb86.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d.
Import Qza02 Qz9fa Qz891 Qzc3 Qz2cd Qz941 Qz2d2 Qz9bb.
Import Qza19 Qza07 Qz8f3 Qza03.
Import Qza7c Qz425 Qz2d1 Qz5ec.
Import Qz99a Qz56 Qz64 Qzb7f Qzb7b Qzb81 Qzb24 Qzb21 Qzaff Qzb5b Qza7b.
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
mapped start ->reached Qz1e.entry_call start insert_choice s ->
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
End Qzb86.

Module Qzb87.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qzb86 Qzb7f Qzaff Qzb5b Qzb24.
Theorem framed_tracked_typed_root_branch_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzb87.

Module Qzb88.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535.
Import Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz367 Qz891 Qza30 Qz35d.

Import Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qza34 Qza35 Qza5d Qza6f Qza5c Qz7c.
Import Qza80 Qza7e Qz2ce Qz75b Qz75d Qz55 Qz56.
Import Qzb79 Qzb24 Qzb5b Qza8a Qzb21.
Definition parent_slot_kind(k:trie_block_kind)(parent slot:word64):=
(k=extension_block /\slot=(parent+n2w 48)%w) \/(k=branch_block /\exists i,i<16 /\slot=Qz425.slot_address parent i).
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
End Qzb88.

Module Qzb89.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qza8a Qza80 Qza8b.
Import Qz440 Qzb88 Qzb86 Qzb24 Qzaff Qzb5b Qza8c.
Lemma loaded_child_apart {F}(s:state 64 F)h live kinds parent slot child:indexed_node_data s h live kinds ->live parent ->
parent_slot_kind(kinds parent)parent slot ->memory s slot=Word child ->child<>parent.
Proof.
intros(_ & _ & E) In [(K & ->)|(K & i & B & ->)] Cell;specialize(E parent In);rewrite K in E.
- rewrite Cell in E;exact E.
- specialize(E i B);unfold slot_at in E;rewrite Cell in E;exact E.
Qed.
Theorem framed_tracked_typed_interior_branch_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size arr count:
mapped start ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzb89.

Module Qzb8a.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.
Import Qz9b4 Qz9b5 Qz9df Qz916.
Import asm.
Import Qz9e0 Qz973 Qza2b Qza33 Qz9c1 Qz9ba Qz9b9 Qz8f3.
Import Qzb71 Qzb24 Qzaff Qzb5b Qzb77 Qz2ac.
Theorem framed_tracked_assigning_typed_index_leaf (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds hdr key len level dst p l arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->has_word s(strlit "vptr")p ->has_word s(strlit "vlen")l ->indexed_value_range h p l ->indexed_node_data s h live kinds ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
has_word t dst hp /\tracked_retained_typed_root s t h hp live kinds hp leaf_block arr count /\(index_table_frame track) t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound Pt0 Vl0 Range Data Descs Room E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzb8a.

Module Qzb8b.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qza8a Qza80 Qza8b.
Import Qza8e Qza33 Qz9e0 Qz9b5.
Import Qzb67 Qzb88 Qzb8a Qzb77 Qzb5b Qzb24 Qzaff Qzb21 Qzb74 Qzb6b.
Theorem framed_tracked_typed_interior_null_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->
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
End Qzb8b.

Module Qzb8c.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qza8a Qza80 Qza8b.
Import Qza8e Qza33 Qz9e0 Qz9b5.
Import Qza8f Qza96 Qza1a Qz9c1.
Import Qzb88 Qzb82 Qzb77 Qzb5b Qzb24 Qzaff Qzb21 Qzb67.
Theorem framed_tracked_typed_interior_leaf_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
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
End Qzb8c.

Module Qzb8d.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qza8a Qza80 Qza8b.
Import Qza8e Qza33 Qz9e0 Qz9b5.
Import Qza8f Qza96 Qza1a Qz9c1.
Import Qza97 Qza8c Qzada Qz9fe Qza4e.
Import Qzb87 Qzb89 Qzb8b Qzb8c Qzadb Qza7f Qza98 Qzb67 Qzb5b Qzb24 Qzaff.
Definition framed_tracked_typed_insert_exit (track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F) h hdr arr count:=exists r,has_word s(strlit "go")(n2w 0) /\has_word s(strlit "result")r /\typed_returned_node s h r /\tracked_indexed_descriptor_values s arr h count /\(index_table_frame track) s hdr.





Definition framed_tracked_typed_row_outcome (track:bool) `{pair_check : DescriptorPairCheck} {F}(s:state 64 F)h hp live kinds hdr key len arr count:=
(framed_tracked_typed_insert_exit track) s h hdr arr count \/((framed_indexed_insert_next track) s h hp live kinds hdr key len /\indexed_node_data s h live kinds /\tracked_indexed_descriptor_values s arr h count).





Definition framed_tracked_typed_extension_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds root slot node key len level ptr size,
reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->
insertion_parent live kinds root slot ->(slot=n2w 0 \/memory s slot=Word node) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_row,s)=(None,t) ->(framed_tracked_typed_row_outcome track) t h hp live kinds hdr key len arr count.





Theorem framed_tracked_typed_branch_outcome (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzb8d.

Module Qzb8e.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz995 Qza2b Qz361.
Import Qz9ba Qza52 Qza33.
Import Qzb71 Qzb21 Qzb24 Qz2ac.
Import Qz9a4 Qzb77 Qzad4 Qzb79 Qzb5b Qzaff.
Theorem tracked_allocating_typed_leaf `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds nib len vp vl arr count ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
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
End Qzb8e.

Module Qzb8f.
Import Qz9c4.
Import Qzb62.
Import Qz389 Qz65 Qzad4 Qz94.
Import Qz1c6.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a4.
Import Qz9a6 Qzad4 Qza52 Qz9c9 Qz9c1 Qza33 Qz973 Qz9b9 Qz8f3.
Import Qza2b Qz9ba.
Import Qzb8e Qzb7c Qzb77 Qzaff Qzb24 Qzb21 Qzb5b Qzad7 Qz9c6.
Theorem framed_tracked_typed_old_suffix_wrap (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_old_wrap s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_leaf_bind s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_new_side s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->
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
End Qzb8f.

Module Qzb90.
Import Qz9c4.
Import Qzb62.
Import Qza2e.
Import Qz9ba.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qza1 Qz913 Qz911.
Import Qz9a3 Qz425 Qze7.
Import Qz9a6 Qz9a4 Qz94 Qz1c6 Qz38c Qz389.
Import Qz9a7.
Import Qza9a Qzad5 Qzad7 Qzad4 Qza33 Qz973 Qz9b9 Qz8f3.
Import Qzb8e Qzb8f Qzb77 Qzb24 Qzaff Qzb21 Qzb71 Qzb6e Qzb5b Qz2ac.
Definition framed_tracked_typed_suffix_update (track:bool) `{pair_check : DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached Qz1e.entry_call start split_suffix_body s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->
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
reached Qz1e.entry_call start split_extension_body s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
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
End Qzb90.

Module Qzb91.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qza33 Qza52 Qz9c9 Qz973 Qz9b9 Qz8f3.
Import Qzb8e Qzb77 Qzb24 Qzb5b Qzaff.
Theorem framed_tracked_typed_split_wrap (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds hdr seg pl br arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start extension_wrap s ->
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
assert(Enter:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzb91.

Module Qzb92.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz976.

Import Qz99f.
Import Qz9a0 Qz9a1 Qz916 Qz8c.
Import asm.
Import Qz9a2 Qza9a Qza9b Qza33 Qz9c1 Qza2e Qz9b9 Qz8f3 Qz973.
Import Qzb90 Qzb91 Qzb77 Qzb24 Qzaff Qzb5b.
Theorem framed_tracked_typed_extension_mismatch (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start extension_mismatch s ->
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
assert(Call:Qz81.entry_call s(strlit "_split_extension")es pc ls rt) by(exists vs;auto).
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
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
assert(End:reached Qz1e.entry_call start extension_wrap after) by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct((framed_tracked_typed_split_wrap track) start after fin h nh more ks hdr seg pl hp arr count M B End Pz(Keep _ _(split_buffer_prefix s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Dz Vz Room Wrap)as(r & tag & R & Age & (endhp & final & tags & Pfin & Dfin & Vfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[destruct Age as[->| ->];[lia|pose proof Pz as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks hp BrIn);lia]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Dfin|split;[exact Vfin|split;[exact Mem|split;[exact Kr|split]]]]]|exact Tfin]]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Buf0;exact(K2 _ _(Keep _ _ Buf0)).
Qed.
End Qzb92.

Module Qzb93.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973 Qz976.
Import Qz9b4 Qz9b1 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz367 Qz891 Qza30 Qz35d.

Import Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qza34 Qza35 Qza5d Qza6f Qza5c Qz7c.
Import Qza99 Qza9c Qza9a Qza03 Qz99f Qz9a1 Qza80 Qzad2 Qz1c7 Qza33 Qz2d1.
Import Qzb92 Qzb77 Qzb7f Qzaff Qzb24 Qzb5b.
Theorem framed_tracked_typed_insert_extension (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_extension s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->has_word s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->indexed_node_data s h live kinds ->indexed_value_range h ptr size ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->evaluate(insert_extension,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\w2n hp<=w2n r /\tracked_retained_typed_root s t h hp live kinds r tag arr count /\(index_table_frame track) t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B At Pool In Kind Buf N (K & Len & Lv & P & V) Off Bound Low T Data Range Desc Room E.
destruct(reached_extension_arms start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Site),(reached_domain _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qzad2.reached_byte_order _ _ _ _ Site),(Qzad2.reached_byte_order _ _ _ _ At);reflexivity).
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
End Qzb93.

Module Qzb94.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz976.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d.
Import Qza02 Qz9fa Qz891 Qzc3 Qz2cd Qz941 Qz2d2 Qz9bb.
Import Qza19 Qza07 Qz8f3 Qza03.
Import Qza7c Qz425 Qz2d1 Qz5ec.
Import Qzad3 Qzad8 Qza8b Qza80 Qz99e Qz75f Qza33.
Import Qzb93 Qzb77 Qzb7f Qzaff Qzb24 Qzb5b Qzb81 Qz973.
Theorem framed_tracked_typed_extension_dispatch (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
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
End Qzb94.

Module Qzb95.
Import Qz9c4.
Import Qzb62.
Import Qzb21.
Import Qzb5b Qz973.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz891.
Import Qz99d Qz99c.
Import Qza7d Qza7e Qza03 Qz8f3 Qz9c3 Qz9b9 Qz973 Qz425.
Import Qza8a Qza80 Qza8b.
Import Qza98 Qzad9 Qz9b5 Qza33.
Import Logic.FunctionalExtensionality.
Import Qzb8d Qzb94 Qzb88 Qzb7f Qza7e Qzadb Qzb77 Qzb24.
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
End Qzb95.

Module Qzb96.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973.
Import Qz9b1 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza02 Qz9fa Qz941 Qz2d2 Qz9bb.
Import Qza03 Qz9e1 Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da Qz976.
Import Qz9b4 Qz9b3 Qz9e0 Qz9e2.
Import Qza05 Qz9e3 Qz9de Qz9b5.
Import Qz8f3 Qz3ab Qzb83 Qzb84 Qza06 Qzb85 Qzb5b Qzb24 Qzaff Qzb53 Qzb6b Qzb67.
Local Opaque guestAst guest_table evaluate.
Theorem tracked_typed_leaf_insert_update `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h node vp vl arr count:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room E.
pose proof(path_insert_leaf_update start s t h node M B At H Old Own Cell Nz Tag E)as(q & Hq & Q & Tree).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzb96.

Module Qzb97.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz976.
Import Qz997.

Import Qz99d.
Import Qza7f Qza80 Qza03 Qz9b9 Qz8f3 Qza88 Qza89 Qz425 Qz9b5 Qz973.
Import Qza8c Qza8d.
Import Qzadb.
Import Qzb8d Qzb8b Qzb8c Qzb5b Qzb67 Qzb24 Qzaff Qza98.
Definition typed_insert_cursor {F}(s:state 64 F)(live:word64->Prop)(kinds:word64->trie_block_kind)(root slot node:word64):=
(slot=n2w 0 /\live node /\node<>n2w 0 /\(kinds node=extension_block \/kinds node=branch_block)) \/
(live root /\indexed_child_slot live kinds slot /\memory s slot=Word node /\live_child live node).
Theorem framed_tracked_typed_cursor_row (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->(framed_tracked_typed_extension_row track) start h hdr arr count ->reached Qz1e.entry_call start insert_row s ->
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
forall s t hp live kinds root slot node key len level ptr size,reached Qz1e.entry_call start(While descent_guard insert_row)s ->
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
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((framed_tracked_typed_cursor_row track) start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)
as[(r & Off & R & Pr & Du & Tt)|((pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB) & Du & Vu)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz1e.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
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
End Qzb97.

Module Qzb98.
Import Qz9c4.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973.
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza02 Qz9fa Qz891 Qzc3 Qz941 Qz2d2 Qz9bb.
Import Qza03 Qz9e1.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz976.
Import Qz997.
Import Qza04.
Import Qz8f3 Qz5d5.
Import Qzb96 Qzb97 Qzb8d Qzb67 Qzb5b Qzb24 Qzaff Qzb84 Qzb53.
Theorem framed_tracked_typed_internal_insert_body (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h hp live kinds node key len ptr size arr count ret hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(framed_tracked_typed_extension_row track) start h hdr arr count ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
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




Import Qz9da Qza06 Qz9b4 Qz9b3.
Local Opaque guestAst guest_table evaluate.
Theorem framed_tracked_typed_internal_insert_update (track:bool) `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F) h node vp vl arr count hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->(framed_tracked_typed_extension_row track) start h hdr arr count ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Proof.
intros M B At H Old Own Cell Nz Tag Typed P0 L0 Range Descs Room Low Table Ext E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzb98.

Module Qzb99.
Import Qzb62.
Import Qzb76 Qz41a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz975 Qz973.
Import Qz9b1 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz9a6 Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535.
Import Qz9c3 Qz97e Qza00 Qz6e3 Qza01 Qz97d Qz425.
Import Qza02 Qz9fa Qz941 Qz2d2 Qz9bb.
Import Qza03 Qz9e1 Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz97b.
Import Qz9da Qz976.
Import Qz9b4 Qz9b3 Qz9e0 Qz9e2.
Import Qza05 Qz9e3 Qz9de Qz9b5.
Import Qz8f3 Qz3ab Qzb83 Qzb84 Qza06 Qzb85 Qzb5b Qzb24 Qzaff Qzb53 Qzb6b Qzb67.
Local Opaque guestAst guest_table evaluate.
Import Qzb95 Qzb98 Qzb96 Qzb85.
Theorem tracked_positive_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h hdr arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_update_arm s ->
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
End Qzb99.

Module Qzb9a.
Import Qzb62.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9b3 Qz9ab Qz9ac.

Import Qz9f4 Qz9f3 Qz9f0 Qz9ef Qz9ea Qz8f3 Qz3ab.
Import Qz9f5 Qza1e Qz5d5.
Import Qzb66 Qzb53 Qzb54 Qzb67 Qzb69 Qzb6a Qzaff Qzb5b Qz9b9 Qzb24 Qz935.
Local Opaque guestAst guest_table evaluate.
Lemma structural_typed_handle {F}(s:state 64 F) h:typed_root_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & root & live & kinds & (out & dst & sec & Hp & O & D & Room & Low & Key & Above & Sec & Blocks & Graph & Paths & High) & _ & Cell & In).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Import Qzb99.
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
End Qzb9a.

Module Qzb9b.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz977 Qz64.
Import Qz9e8 Qz978 Qz8f3.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5f3.
Import Qz9f6 Qz9f5 Qz9b5 Qz9b1.
Import Qz9f7 Qza20 Qza1e Qz5d5.

Import Qzb1e Qz450 Qz23 Qz159 Qze0 Qzb54 Qzb5c Qzb5e Qzb55 Qzb5b Qzaff Qzb24 Qzae1 Qz955 Qz973 Qz2.
Import Qzb61 Qzb66 Qzb9a.
Theorem validated_descriptor_builder input ctxt s0 k hdr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved;apply(descriptor_rows_build input ctxt s0 k hdr lower D Prior Saved).
apply(descriptor_rows_via_setter input ctxt s0 k hdr lower D);apply positive_descriptor_setter.
- split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)].
- exact(declaration_base _ _ _ D).
Qed.
End Qzb9b.

Module Qzb9c.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz8b8.
Import Qzb1e Qzb55 Qzb5c Qzb5b.
Import Qzb60 Qzb5e Qzb9b Qzaea.
Theorem validated_transaction_trie input ctxt s0 k pre last hdr dst wd arr (n:N) mark ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\
evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\sponge_block_table b hdr.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved EndTime;eapply(typed_transaction_trie input ctxt s0 k pre last hdr dst wd arr n mark ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
Theorem validated_withdrawals_trie input ctxt s0 k s t hdr wd (n:N) ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved E Cut;eapply(typed_withdrawals_trie input ctxt s0 k s t hdr wd n ret lower D);try eassumption.
exact(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved).
Qed.
End Qzb9c.

Module Qzb9d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Theorem returning_header_transaction_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qzb9d.

Module Qzb9e.
Import Qz42.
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

Import Qz5e Qz7f Qzc.
Import Qz27c Qzb3 Qz1c.
Import string.
Import mlstring.
Import Ast.
Import Qz3 Qz5.
Import Qz282 Qz5f3 Qz1 Qz4f Qz4a Qz41 Qz26.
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
End Qzb9e.

Module Qzb9f.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qzb9e Qz7ab.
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
destruct(Qz8f.seq_return_after index_loop _ head final ret(fun x y v X=>byte_flow_sound index_loop eq_refl x y _ X) Phase)as(post & Loop & _).
assert(Args:has_word head(strlit "slice_arr")arr /\has_word head(strlit "n")n).
{ unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(returning_index_loop_count head post arr n (path_mapped _ _ _ _ M To)Cap(proj1 Args)(proj2 Args)eq_refl Loop).
Qed.
End Qzb9f.

Module Qzba0.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz4f Qz67.
Import Qz1c5 Qzae7.
Import Qzae8 Qzae9.
Import Qzaea Qzb18 Qzb15 Qz8b8.
Import Qzb1e Qzb55 Qzb5c Qzb5d.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->matched_builder_result entry hdr lower.
Import Qzb9f Qzb18 Qzb9c.
Theorem returning_withdrawals_table input ctxt s0 k s t hdr wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qzba0.

Module Qzba1.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Theorem guest_decoder_hash_layout input (start s t:state 64 HostMemory) base scratch hash ret:
mapped start ->reached Qz1e.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1e.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_hash_layout input start a t base scratch hash ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Low Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_hash_layout input(start s t:state 64 HostMemory)base scratch hash:
mapped start ->reached Qz1e.entry_call start input_call s ->heap_ptr_at s base ->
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
- assert(Entry:Qz81.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1e.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_hash_layout input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run) as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply bind_same|exact Layout].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qzba1.

Module Qzba2.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Local Opaque guestAst evaluate_decls.
Theorem installed_decoder_hash_inputs input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base scratch fin,heap_ptr_at s base /\w2n scratch+32<=w2n base /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in has_word t(strlit "si")si /\payload_request_inputs(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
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
End Qzba2.

Module Qzba3.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz2b5 Qz1c.
Import Qz7fa Qz992 Qz827 Qz80f Qz4f5 Qz171 Qz837 Qz8f Qz55.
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
End Qzba3.

Module Qzba4.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qz3ae Qz2f0 Qz2f1 Qz2db Qz7c1 Qz5be Qz3ad Qz318 Qz31e.
Definition verify_binding_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "verify_stateless_new_payload")|_=>false end.
Example verify_writer_check:forallb(excluded_entry verify_binding_mark Qz3ad.writer_family)(functions guestAst)=true.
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
End Qzba4.

Module Qzba5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz7c2.
Import Qz453 Qz44d Qz19a Qz44c Qz76 Qz450 Qza Qz63 Qz75 Qze1 Qz4f9 Qz4.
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
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ decoder_only_main _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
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
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ decoder_only_main _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail) end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _) end;rewrite(proj1 M) in L.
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
reached Qz1e.entry_call start input_call d ->guest_arenas d.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & z & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with En:Qz81.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>change(reached(Seq first_initializer after_mem_init)en input_call d) in Tail;
destruct(skip_before_decode first_initializer after_mem_init en d input_call (proj1 M) eq_refl eq_refl Tail) as(a & Init & Rest);
exact(main_input_arenas F a d (mapped_preserved _ en _ _ Init M)(first_initializer_arenas en a M Base Init) Rest) end.
Qed.
End Qzba5.

Module Qzba6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz7c2.
Theorem decoder_permanent_sponge {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
decode_mark p=true ->reached Qz1e.entry_call s p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End Qzba6.

Module Qzba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608.
Import Qz77f Qz173 Qz3ab Qz3ae Qz3ac.
Import Qz7c1 Qz7c2.
Import Qz453 Qz44d Qz19a Qz44c Qz76 Qz450 Qza Qz63 Qz75 Qze1 Qz4f9 Qz4.
Import Qzba5 Qzba6 Qz3b7 Qz41a Qz44e Qz44f Qz17c Qz7fa Qz2ac.
Definition hash_marker:=invokes_name(strlit "htr_new_payload_request").
Example payload_hash_unique_call:forallb(excluded_entry hash_marker outside_main)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hash_prefix_arenas {F}(c h:state 64 F):mapped c ->guest_arenas c ->reached after_decode c payload_hash_call h ->guest_arenas h.
Proof.
intros M A R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(q & z & E & Tail)];[discriminate Bad|].
unfold after_decode in E;inversion E;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ payload_hash_unique_call _ _ _ _ _ _ (proj1 M) H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ payload_hash_unique_call _ en _ _ (proj1 M) Ex Tail) as Bad;discriminate Bad end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & L & _) end;rewrite(proj1 M) in L.
match goal with Call:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>pose proof(alloc_arena_call _ _ _ _ L (dec_clock c) mid _ M A Call) as Az;pose proof(mapped_preserved _ en _ _ Call M) as Mz end.
destruct(reach_first _ _ _ _ Tail) as[(Bad & _)|(q & v & Step & More)];[discriminate Bad|].
inversion Step;subst.
+ destruct(reach_first _ _ _ _ More) as[(_ & <-)|(pc2 & u2 & Edge & Later)];[exact Az|].
inversion Edge;subst.
match goal with H:Qz81.entry_call ?source _ _ _ _ _|-_=>pose proof(excluded_body _ _ payload_hash_unique_call source _ _ _ _ _ (proj1 Mz) H eq_refl) as Ex end.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start input_call d ->
evaluate(input_call,d)=(None,c) ->reached after_decode c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->
heap_ptr_at d base ->guest_arenas t /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\
w2n sponge_frontier<=w2n base<=w2n heap_limit.
Proof.
intros M Base Site Dec Path Hash Hp;pose proof(path_mapped _ _ _ _ M Site) as Md.
pose proof(mapped_preserved _ _ _ _ Dec Md) as Mc;pose proof(path_mapped _ _ _ _ Mc Path) as Mh.
pose proof(installed_input_arenas start d M Base Site) as Ad.
pose proof(Qz450.decoded_arenas d c Md Ad Dec) as Ac.
pose proof(hash_prefix_arenas _ _ Mc Ac Path) as Ah.
split;[exact(arena_check_sound _ checkpoint_env_sound payload_hash_call ltac:(change(checkpoint_env(strlit "htr_new_payload_request")=true);apply(proj1(forallb_forall _ _) checkpoint_members);cbn [checkpoint_routines map List.In];tauto) h t None Mh Ah Hash Logic.I)|].
destruct(decoder_permanent_sponge start d input_call M Base eq_refl Site) as((St & Pad & Layout) & hp & Ptr & Low & Cap).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-;split;[|auto].
apply(inherited_sponge_layout d c h t _ _ _ Md Dec Path Hash);unfold keccak_scratch_layout;auto.
Qed.
End Qzba7.

Module Qzba8.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Import Qz879 Qz8c Qz51 Qz50 Qze6.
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
End Qzba8.

Module Qzba9.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Import Qz879 Qz8c Qz51 Qz50 Qze6.
Import Qzba8 Qz7aa Qz7b1 Qz7ab Qz7af Qz7b0 Qz7a6 Qz7a7 Qz3ab Qz334 Qz63 Qz76 Qz18 Qz1e Qz2ac Qz2b5 Qz17c Qz4a.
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
mapped start ->reached Qz1e.entry_call start(witness_binding name)s ->has_word s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
preserved_witness_globals(w2n si+off+16)scratch(globals s) ->
evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M At P Fits Low G E;pose proof(path_mapped _ _ _ _ M At) as Ms.
assert(Shape:witness_binding name=list_write name off(list_arguments(witness_binding name))(after_list_stores(witness_binding name)))
by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
rewrite Shape in At,E.
destruct(witness_list_count_frame Qz1e.entry_call start s t name off (list_arguments(witness_binding name))(after_list_stores(witness_binding name)) si ret (preserved_witness_globals(w2n si+off+16)scratch)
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
End Qzba9.

Module Qzbaa.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Import Qz879 Qz8c Qz51 Qz50 Qze6.
Import Qzba8 Qz7aa Qz7b1 Qz7ab Qz7af Qz7b0 Qz7a6 Qz7a7 Qz3ab Qz334 Qz63 Qz76 Qz18 Qz1e Qz2ac Qz2b5 Qz17c Qz4a.
Import Qzba9 Qz79b Qz2e9 Qz320 Qzfc.
Definition witness_list_mark name (p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=name)|_=>false end.
Theorem witness_prefix_count {F}(start s t:state 64 F) p name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
prefix_target(witness_list_mark name)[strlit "si"] p=Some(witness_binding name) ->
arena_check decoder_heap_table (before_mark(witness_list_mark name)p)=true ->
call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(witness_list_mark name)p)=true ->
mapped start ->reached Qz1e.entry_call start p s ->has_word s(strlit "si")si ->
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
End Qzbaa.

Module Qzbab.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Import Qz879 Qz8c Qz51 Qz50 Qze6.
Import Qzba8 Qz7aa Qz7b1 Qz7ab Qz7af Qz7b0 Qz7a6 Qz7a7 Qz3ab Qz334 Qz63 Qz76 Qz18 Qz1e Qz2ac Qz2b5 Qz17c Qz4a.
Import Qzba9 Qz79b Qz2e9 Qz320 Qzfc.
Import Qzbaa Qz79e.
Theorem request_declarations_witness_count {F}(start s t:state 64 F) name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->reached Qz1e.entry_call start request_payload_declarations s ->has_word s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
preserved_witness_globals(w2n si+off+16)scratch(globals s) ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice;apply(witness_prefix_count start s t request_payload_declarations name off si scratch ret Choice);
destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End Qzbab.

Module Qzbac.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Import Qz879 Qz8c Qz51 Qz50 Qze6.
Import Qzba8 Qz7aa Qz7b1 Qz7ab Qz7af Qz7b0 Qz7a6 Qz7a7 Qz3ab Qz334 Qz63 Qz76 Qz18 Qz1e Qz2ac Qz2b5 Qz17c Qz4a.
Import Qzba9 Qz79b Qz2e9 Qz320 Qzfc.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qz159 Qz23 Qzbab Qzbaa Qz7ca Qz845 Qz79e Qze Qz4f Qz18 Qza Qz204 Qz726 Qz72a Qz278 Qz7c0.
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
reached Qz1e.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->heap_ptr_at s base ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice D At E Hp;destruct(installed_decoder_bytes input ctxt s0 k s t D At E) as(b & scratch & Hb & Bytes).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(decoded_request_view input (set_clock k s0) t base scratch M Bytes) as(_ & View).
exact(witness_count_from_request input _ t base scratch name off Choice M View).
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb5b Qz82c Qz83c Qz840 Qz83f Qz50 Qz51.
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
End Qzbad.

Module Qzbae.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz794 Qz78b Qz83f Qzb5b Qzb5a Qz83e Qz78a Qz78f Qz3ab Qz81 Qz159 Qz83c.
Theorem payload_split_indexed_values {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\raw_descriptor_values b arr hp n /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached Qz1e.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz81.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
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
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached Qz1e.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qzbae.

Module Qzbaf.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzbad Qzb5b Qzbae Qz83f Qz794 Qz840 Qz989 Qz82c Qz159 Qz3ab Qz83c.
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
End Qzbaf.

Module Qzbb0.
Import Qz5c1.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz362 Qz5cf Qz3f5 Qz38d Qz1c5.
Import Qz5d0 Qz38b.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz362 Qz5cf Qz3f5 Qz38d Qz1c5.
Import Qz5d0 Qz38b.
Import Qzbb0 Qz9f Qz371 Qz63 Qz383 Qz76 Qze0 Qz173 Qze3.
Import Qz159 Qz2ef.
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
End Qzbb1.

Module Qzbb2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz6a6 Qz6a5 Qz8c5 Qz159 Qz4f Qz8c Qz50 Qz4a Qz18 Qzbb1 Qz3 Qz5.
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
End Qzbb2.

Module Qzbb3.
Import Qz5c1.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz362 Qz5cf Qz3f5 Qz38d Qz1c5.
Import Qz5d0 Qz38b.
Import Qzbb0 Qz9f Qz371 Qz63 Qz383 Qz76 Qze0 Qz173 Qze3.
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
Import Qzef.
Import ProtectedGlobal Qz2b5.
Lemma encoding_keeps_block_pointer {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_transaction).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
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
Import Qz37e Qz1af Qz38a.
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




Import Qzbb3.
End Qzbb4.

Module Qzbb5.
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
Import Qz69 Qz51 Qzbb2 Qzbb4 Qzbb3 Qz38a Qz3b8 Qz81 Qz1e Qz1 Qz4a Qz159 Qzd4 Qz4f Qz9f Qz4d Qz50 Qz371 Qz2ac Qz18 Qz5 Qz3.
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
End Qzbb5.

Module Qzbb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import lemmas.
Import asm.
Import Qze0 Qze7 Qz839 Qz78b Qz82c Qz4a.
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
End Qzbb6.

Module Qzbb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c2 Qz383 Qz3b8 Qz4f9.
Import lemmas.
Import asm.
Import Qze0 Qze7 Qz839 Qz78b Qz82c Qz4a.
Import Qzbb6.
Lemma transaction_span_end {F}(s:state 64 F) arr p limit n k (h:word 64):
transaction_spans(memory s)arr p limit n ->k<n ->w2n p+limit<=w2n h ->
exists ptr len,memory s(arr+n2w(16*k))%w=panSem.Word ptr /\
memory s(tx_length_cell arr k)=panSem.Word len /\w2n p<=w2n ptr /\w2n ptr+w2n len<=w2n p+limit.
Proof.
intros Rows K Fit;destruct(Rows k K)as(a & b & Bounds & P & L).
exists(p+n2w a)%w,(n2w(b-a));split;[exact P|split;[exact L|]].
pose proof(w2n_lt h);rewrite frame_slot_offset by lia;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
Lemma transaction_spans_frame {F}(s t:state 64 F)arr p limit n:
w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
transaction_spans(memory s)arr p limit n ->transaction_spans(memory t)arr p limit n.
Proof.
intros Room Keep Old k K;destruct(Old k K)as(a & b & Size & P & L);exists a,b;split;[exact Size|].
unfold tx_length_cell in *;rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3.
Import Qz51 Qz40 Qz35d Qz9e Qz83a Qz839 Qz78c Qz82c Qz150 Qz42 Qz41 Qz50.
Import Qzbb6.
Lemma guarded_span_store {F}(s t:state 64 F) arr p len prev curr j:
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "o")curr ->has_word s(strlit "prev")prev ->
w2n prev<=w2n curr<=len ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->
transaction_spans(memory s)arr p len(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(if_previous,s)=(None,t) ->transaction_spans(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old Open E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold if_previous in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(signed_positive_index s k ltac:(lia) I)in E.
rewrite J;apply(close_transaction_span s t (strlit "i") "o" "prev" arr p k curr prev len);try assumption;try lia;apply Open;lia.
Qed.
Theorem split_row_spans {F}(s t:state 64 F) arr p len first prev j:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "prev")prev ->has_word s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->transaction_spans(memory s)arr p (w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(split_row,s)=(None,t) ->transaction_spans(memory t)arr p (w2n len) j /\exists curr,has_word t(strlit "prev")curr /\w2n curr<=w2n len /\memory t(arr+n2w(16*j))%w=Word(p+curr)%w.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old Open E;rewrite split_row_shape in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Body & ->);destruct(op_returns_word _ _ _ _ Read) as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s) in *.
assert(O:has_word b(strlit "o")curr) by apply bind_same.
assert(K:forall key w,key<>strlit "o" ->has_word s key w ->has_word b key w) by(intros;apply bind_other;congruence).
destruct(seq_done _ _ _ _ Body) as(u & Check & Next).
destruct(split_order_normal b u curr first len prev C O (K (strlit "first") _ ltac:(discriminate) Fst) (K (strlit "len") _ ltac:(discriminate) L)
(K (strlit "prev") _ ltac:(discriminate) Pr) Check) as(Range & Same);subst u.
destruct(seq_done _ _ _ _ Next) as(z & Maybe & Rest).
pose proof(guarded_span_store b z arr p (w2n len) prev curr j (K (strlit "arr") _ ltac:(discriminate) A) (K (strlit "i") _ ltac:(discriminate) I) O
(K (strlit "prev") _ ltac:(discriminate) Pr) Range Limit ltac:(lia) Old Open Maybe)as Prior.
assert(Kept:forall key w,Qz42.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(Qz42.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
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
- intros k B;destruct(Prior k B)as(a & d & Range0 & Pk & Lk);exists a,d;split;[exact Range0|].
unfold indexed_word in Frame;rewrite word_mul_n2w in Frame.
change(memory y(arr+n2w(16*k))%w=Word(p+n2w a)%w /\memory y(tx_length_cell arr k)=Word(n2w(d-a))).
split;rewrite Frame;try assumption;intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exists curr;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|split;[lia|]].
unfold indexed_word in Written;rewrite word_mul_n2w in Written;replace(16*j)with(j*16)by lia;exact Written.
Qed.
End Qzbb8.

Module Qzbb9.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3.
Import Qz51 Qz40 Qz35d Qz9e Qz83a Qz839 Qz78c Qz82c Qz150 Qz42 Qz41 Qz50.
Import Qzbb6.
Import Qz83b Qzbb8 Qz2 Qz26.
Theorem split_loop_spans {F} arr p len first n:forall (s t:state 64 F) j prev,
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->has_word s(strlit "first")first ->
has_word s(strlit "count")(n2w n) ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->transaction_spans(memory s)arr p (w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(While split_loop_test split_row,s)=(None,t) ->transaction_spans(memory t)arr p (w2n len)(n-1) /\exists last,has_word t(strlit "prev")last /\(0<n ->w2n last<=w2n len) /\(0<n ->memory t(arr+n2w(16*(n-1)))%w=Word(p+last)%w).
Proof.
intros s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old Open E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(split_count_guard s j n I Count Le Small) in E.
destruct(N.ltb_spec j n) as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn [ValWord negb] in E;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in E;cbn [negb] in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Bad;destruct r;try discriminate E;contradiction.
- destruct(split_row_spans (dec_clock s) u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia) ltac:(lia) Old Open Row) as(Sizes & last & Prev & Last & OpenNext).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(K:forall key w,Qz42.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(Qz42.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) ltac:(replace(j+1-1) with j by lia;exact Sizes) ltac:(intros _;replace(j+1-1) with j by lia;exact OpenNext) E).
Qed.
End Qzbb9.

Module Qzbba.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3.
Import Qz51 Qz40 Qz35d Qz9e Qz83a Qz839 Qz78c Qz82c Qz150 Qz42 Qz41 Qz50.
Import Qzbb6.
Import Qz83b Qzbb8 Qz2 Qz26.
Import Qz8c Qz4d Qzbb9 Qz83c Qz78e Qz8f.
Theorem split_written_spans {F}(s t:state 64 F) arr p len first n ret:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=split_answer arr n /\transaction_spans(memory t)arr p (w2n len)n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite split_after_reserve_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init) as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first)) by(apply bind_other;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->has_word s key w ->has_word b key w)
by(intros;unfold b;apply bind_other;[congruence|apply bind_other;congruence]).
destruct(Qz8f.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_spans arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) ltac:(lia) Loop) as(Sizes & last & Prev & Bound & Open).
assert(Ku:forall key w,Qz42.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(Qz42.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku (strlit "arr") _ eq_refl Ab) as Au;pose proof(Ku (strlit "count") _ eq_refl Nb) as Nu;pose proof(Ku (strlit "len") _ eq_refl Lb) as Lu.
destruct(return_after_store _ _ _ _ _ _ Tail) as(y & Put & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ay:has_word y(strlit "arr")arr) by(unfold has_word;rewrite Ly;exact Au).
assert(Ny:has_word y(strlit "count")(n2w n)) by(unfold has_word;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn [split_result evaluate_body eval loc extra.OPT_MMAP] in End;rewrite Ay,Ny in End;cbn [option.OPTION_BIND option_map] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(transaction_spans(memory y)arr p (w2n len)n);destruct(N.eq_dec n 0) as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1) by(unfold k;lia);rewrite Eq in Nu.
rewrite Eq;apply(close_transaction_span u y (strlit "count") "len" "prev" arr p k len last (w2n len));try assumption;try lia;try(apply Open;lia).
Qed.
End Qzbba.

Module Qzbbb.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz78a Qz78f Qz7a2 Qz83e Qzb59 Qzb57 Qz83c Qz839 Qz83b Qz78e Qz159 Qz150 Qz3ab ProtectedGlobal Qz4d Qz78c Qz40.
Import ast.
Import Qzbba Qzbb6.
Theorem allocated_split_spans {F}(s t:state 64 F) hp p len first n ret:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=split_answer hp n /\transaction_spans(memory t)hp p (w2n len)n /\allocated_through(w2n hp+16*n)(globals t).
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
destruct(split_written_spans b fin hp p len first n ret C (bind_same _ _ _) (K (strlit "p") _ ltac:(discriminate) P)
(K (strlit "len") _ ltac:(discriminate) L)(K (strlit "first") _ ltac:(discriminate) Fst)(K (strlit "count") _ ltac:(discriminate) Nw) Small Cap ltac:(lia) Tail) as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(heap_next hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound (strlit "heap_ptr") _ (@routine_keeps_global_sound F (strlit "heap_ptr") 4) split_after_reserve eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma split_nonempty_spans {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_nonempty,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=split_answer hp n /\transaction_spans(memory t)hp p (w2n len)n /\allocated_through(w2n hp+16*n)(globals t).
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
exists(w2n cnt);split;[exact Small|];exact(allocated_split_spans c fin hp p len first (w2n cnt) ret M H Hi
(K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)(K (strlit "len") _ ltac:(discriminate) ltac:(discriminate) L)
ltac:(apply bind_other;[discriminate|exact Fb]) ltac:(rewrite n2w_w2n;apply bind_same) Small Cap Alloc).
Qed.
Theorem installed_split_spans {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\transaction_spans(memory t)arr p (w2n len)n /\(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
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
rewrite(evaluate_eqn panLang.Skip s) in E;destruct(split_nonempty_spans s t hp p len ret M H Hi P L Cap E) as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End Qzbbb.

Module Qzbbc.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz794 Qz78b Qz83f Qzb5b Qzb5a Qz83e Qz78a Qz78f Qz3ab Qz81 Qz159 Qz83c.
Import Qzbbb Qzbb6.
Lemma split_answer_unique a b n m: n<1073741824 ->m<1073741824 ->split_answer a n=split_answer b m -> a=b /\n=m.
Proof. intros N M E;unfold split_answer in E;injection E as A B;rewrite !N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);auto. Qed.
Theorem payload_split_spans {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\(raw_descriptor_values b arr hp n /\transaction_spans(memory b)arr (p+lo)%w (w2n hi-w2n lo)n) /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached Qz1e.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz81.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_indexed_values en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B ltac:(lia) ltac:(lia) Call) as(arr & n & Ans & Small & Sizes & Where & Heap) end.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_spans en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B Call)as(arr2 & n2 & Ans2 & Sm2 & Spans & _) end.
destruct(split_answer_unique _ _ _ _ Small Sm2 (eq_trans(eq_sym Ans)Ans2))as[<- <-];subst val;rewrite(proj1 WORD_ADD_0),Size in Spans.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact(conj Sizes Spans)|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached Qz1e.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qzbbc.

Module Qzbbd.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzbad Qzb5b Qzbae Qz83f Qz794 Qz840 Qz989 Qz82c Qz159 Qz3ab Qz83c.
Import Qzbb6 Qzbbc Qzbb7.
Theorem returned_split_spans {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->w2n sponge_frontier<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\heap_ptr_at t top /\w2n arr+16*n<=w2n top<=w2n heap_limit /\transaction_spans(memory t)arr (base+lo)%w (w2n wd-w2n lo)n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(payload_split_spans s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & (Values & Spans) & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:has_word b(strlit "pl")pl)by(unfold has_word;rewrite Local by discriminate;exact P).
destruct(payload_transaction_values b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia) Values Body)
as(u & Ptr & Cnt & V & Pub & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w)by(intros k w Ne;unfold has_word;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=guest_table)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(payload_withdrawal_result u last pl len bal wd out C (Inherit (strlit "pl") pl ltac:(discriminate) P)(Inherit (strlit "len") len ltac:(discriminate) L)
(Inherit (strlit "o_bal") bal ltac:(discriminate) B)(Inherit (strlit "o_wd") wd ltac:(discriminate) W) Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite frame_slot_offset by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite frame_slot_offset by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(transaction_spans_frame b last arr (base+lo)%w (w2n wd-w2n lo)n ltac:(pose proof(w2n_lt top);lia));[|exact Spans].
intros a A Z;rewrite Keep;[apply Pub;intro Eq;subst a;rewrite frame_slot_offset in A by lia;specialize(Sep ltac:(lia));lia|right;specialize(Sep ltac:(lia));lia].
Qed.
End Qzbbd.

Module Qzbbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz82c Qz44f Qz98c Qzbaf Qzb5b Qzb5c.
Import Qzbb6 Qzbb7 Qzbbd.
Definition descriptors_below_payload {F}(s:state 64 F) arr n (pl:word 64):=forall j,j<n ->exists ptr len,
memory s(arr+n2w(16*j))%w=Word ptr /\memory s(tx_length_cell arr j)=Word len /\
w2n sponge_frontier<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl.
Definition decoded_tx_spans {F}(s:state 64 F)pl (hp:word 64):=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\descriptors_below_payload s arr n pl.
Lemma transport_decoded_spans {F}(s t:state 64 F)pl hp next:
decoded_tx_spans s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->decoded_tx_spans t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V) Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);exact(conj A(conj B Good)).
Qed.
Definition decoded_span_result {F}(t:state 64 F)pl out:=exists top,heap_ptr_at t top /\w2n top<=w2n heap_limit /\out=ValWord pl /\decoded_tx_spans t pl top.
Theorem checked_span_tail_result {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoded_span_result t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached Qz1e.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(returned_split_spans z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C ltac:(lia) Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(split_payload_floor (w2n hp) z t _ (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(exists hp;split;[unfold heap_ptr_at;rewrite Gz,Gb;exact H|lia]) Run Logic.I)as(fin & Hf & FitF).
unfold heap_ptr_at in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
assert(Start:w2n(base+lo)%w=w2n base+w2n lo)by(rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt pl);lia).
intros j J;destruct(transaction_span_end t arr (base+lo)%w (w2n wd-w2n lo)n j pl Values J ltac:(rewrite Start;lia))as(ptr & bytes & PtrCell & LenCell & Bounds).
exists ptr,bytes;split;[exact PtrCell|split;[exact LenCell|]];rewrite Start in Bounds;lia.
Qed.
End Qzbbe.

Module Qzbbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz82c Qz44f Qz98c Qzbaf Qzb5b Qzb5c.
Import Qzbbe.
Definition payload_value_rows (mem:word 64->word_lab 64) arr hp n:=forall j,j<n ->exists ptr len,
mem(arr+n2w(16*j))%w=Word ptr /\mem(tx_length_cell arr j)=Word len /\Qzaff.indexed_value_range hp ptr len.
Record payload_row_evidence (mem:word 64->word_lab 64) arr hp n (pl:word 64) : Prop := {
payload_row_values :> payload_value_rows mem arr hp n;
payload_row_bounds : forall j,j<n ->exists ptr len,mem(arr+n2w(16*j))%w=Word ptr /\mem(tx_length_cell arr j)=Word len /\w2n sponge_frontier<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl
}.
Definition decoded_tx_descriptors {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\payload_row_evidence (memory s) arr hp n pl.
Lemma transport_decoded_descriptors {F}(s t:state 64 F)pl hp next:
decoded_tx_descriptors s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->decoded_tx_descriptors t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V) Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
destruct V as[V Ranges];constructor.
2:{ intros j J;destruct(Ranges j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *;rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);auto. }
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);exact(conj A(conj B(indexed_values_raise hp next ptr len Grow Good))).
Qed.
Definition decoded_descriptor_result {F}(t:state 64 F)pl out:=exists top,heap_ptr_at t top /\w2n top<=w2n heap_limit /\out=ValWord pl /\decoded_tx_descriptors t pl top.
Theorem checked_descriptor_tail_result {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached Qz1e.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(returned_split_indexed_values z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C ltac:(lia) Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(split_payload_floor (w2n hp) z t _ (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(exists hp;split;[unfold heap_ptr_at;rewrite Gz,Gb;exact H|lia]) Run Logic.I)as(fin & Hf & FitF).
unfold heap_ptr_at in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
constructor.
2:{ destruct(checked_span_tail_result start s t hp pl base extra lo wd bal len out Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E)as(top2 & H2 & _ & _ & _ & arr2 & n2 & P2 & N2 & B2 & _ & _ & Ranges).
rewrite Pa in P2;injection P2 as <-;rewrite Nn in N2;injection N2 as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);subst n2;exact Ranges. }
intros j J;destruct(Values j J)as(ptr & vl & A0 & L0 & V0);exists ptr,vl;exact(conj A0(conj L0(indexed_values_raise hp top ptr vl Grow V0))).
Qed.
End Qzbbf.

Module Qzbc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Import Qz98e Qzbbf Qz44f.
Definition descriptor_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp scratch pl base len out,
mapped start ->mapped s ->reached Qz1e.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t pl out.
Lemma descriptor_offsets_result:descriptor_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_descriptor_tail_result start u t hp pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Low Bound Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_descriptor_offset keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
descriptor_stage_result(key::keys)p ->descriptor_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached Qz1e.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Low Bound Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap New Tail).
Qed.
Theorem bound_descriptor_offsets:descriptor_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_descriptor_offset;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
apply(descriptor_offsets_result F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.
Lemma descriptor_setup_store a e p:descriptor_stage_result [] p ->descriptor_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached Qz1e.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Low Bound Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap ltac:(intros k Bad;contradiction) Run).
Qed.
Lemma descriptor_record_setup:descriptor_stage_result [] payload_record_setup.
Proof. apply descriptor_setup_store,descriptor_setup_store,bound_descriptor_offsets. Qed.
Theorem installed_payload_descriptor_layout {F}(start s t:state 64 F) hp scratch base len out:
mapped start ->mapped s ->reached Qz1e.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t hp out.
Proof.
intros Ms M Site H Hi Low Bound Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached Qz1e.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz81.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached Qz1e.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(descriptor_record_setup F start b last top scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact Bound|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qzbc0.

Module Qzbc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842 Qz1c6 Qz4f5 Qz82 Qz55 Qz18.
Import Qz987 Qz98b Qz159 Qz4f Qz837 Qz7a2 Qz35d Qz794 Qz1e.
Import lemmas.
Import Qz98c.
Import Qz98d Qz175.
Import Qz98e Qz98f Qz79b Qz7ab Qz7b3 Qz2ac Qz2b5 Qz17c ProtectedGlobal.
Import Qz990 Qzbc0 Qzbbf Qz44f.
Theorem input_decodes_descriptor_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n sponge_frontier<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached Qz1e.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\has_word u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\decoded_tx_descriptors u pl hp /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(installed_payload_descriptor_layout start entry z pl scratch raw n val M Ms Visit H Hi Raw FitRaw Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold heap_ptr_at;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold has_word;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(transport_decoded_descriptors z u pl hp hp Layout ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n) in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.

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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Import Qz4d Qz159 Qz4f Qz82c Qz837 Qz98f Qz990 Qz79b Qz7b3 Qz7b1 Qz7aa Qz3ab Qz76 Qz7a7 Qz334 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_descriptors {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz1e.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n sponge_frontier<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=panSem.Word pl /\decoded_tx_descriptors t pl fin.
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E.
destruct(input_decodes_descriptor_payload start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap Raw FitRaw A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At) as Mu.
assert(Floor:allocated_through(w2n hp)(globals last)).
{ exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_fields ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia]) Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1 Layout) as PlRoom.
exists fin;split;[unfold heap_ptr_at;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(input_fields_return_value start u last si ret At Siu Run)|].
split;[rewrite Mem,Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(transport_decoded_descriptors u t pl hp fin Layout ltac:(lia)).
intros a Above Fit;rewrite Mem;apply Keep;[lia|exact Fit|right;lia].
Qed.
End Qzbc1.

Module Qzbc2.
Import Qz79b Qz82b.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import Qzbc1 Qzbbf Qz4a Qz44f.
Theorem stateless_input_descriptors {F}(start s t:state 64 F) scratch si p len (limit:word 64) ret:
mapped start ->reached Qz1e.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n sponge_frontier<=w2n p ->w2n limit<=w2n si ->w2n si<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros M Site H Sc Gap Low Lim Hi P L Fit Cap E.
destruct(outer_decoder_context start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(outer_allocation_context start u t scratch (p+n2w 2)%w (len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G1;exact H) P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(allocated_request_header start a t2 scratch (p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact H) Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(payload_offset_context start b t3 si ((p+n2w 2)+n2w 16)%w (wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(checked_request_binding start o t4 scratch lo vh rq (wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia) Lo Vh Rq NLo E4) as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,has_word o k w ->has_word c k w) by(intros k w;unfold has_word;rewrite L5;auto).
set(pl:=heap_next si(n2w 96)) in *.
set(np:=((p+n2w 2)+n2w 16)%w)in *;set(raw:=(np+lo)%w);set(bytes:=(vh-lo)%w).
assert(Wnp:w2n np=w2n p+18).
{ unfold np;rewrite !frame_slot_offset;change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia. }
assert(Wraw:w2n raw=w2n np+w2n lo).
{ unfold raw;rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt limit);lia. }
assert(Wlen:w2n bytes=w2n vh-w2n lo)by(unfold bytes;rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord bytes]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite(K _ _ Npo),(K _ _ Lo),(K _ _ Vh);unfold raw,bytes;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(returned_outer_descriptors start c t4 si pl scratch raw bytes ret M R5 (K _ _ Sio)
ltac:(unfold heap_ptr_at;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity) ltac:(rewrite G5;exact So) Gap Room Top ltac:(lia) ltac:(lia) ltac:(lia) Args E5)as(fin & Hp & CapF & Out & Ptr & Layout).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;assert(Mem:memory t=memory t4)by exact(f_equal fst Final).
exists fin;split;[unfold heap_ptr_at;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|split;[exact CapF|split;[exact Out|split;[rewrite Mem;exact Ptr|]]]].
apply(transport_decoded_descriptors t4 t pl fin fin Layout (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qzbc2.

Module Qzbc3.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qzbc2 Qzbbf Qz44f.
Theorem host_blob_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1e.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros M R Hp Sc Low Frontier Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz81.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz1e.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_descriptors start en end_ scratch si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) Frontier (N.le_refl _) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Obj & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
assert(W:memory last=memory end_)by exact(f_equal fst Mem).
split;[exact Bound|split;[exact Out|split;[change(memory last si=Word(heap_next si(n2w 96)));rewrite W;exact Obj|]]].
apply(transport_decoded_descriptors end_ last (heap_next si(n2w 96))fin fin Layout (N.le_refl _));intros;rewrite W;reflexivity.
Qed.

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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Theorem guest_decoder_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1e.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\(memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin).
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz1e.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_descriptors input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Low Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_descriptors input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz1e.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\has_word t(strlit "si")si /\(memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin).
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz81.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz1e.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_descriptors input start en u base scratch rv M At Hp Sc Gap Low Fit Al O H Dom Run) as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply bind_same|exact Layout].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qzbc3.

Module Qzbc4.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qzb6a Qz7c2.
Example input_key_checks:
List.forallb(excluded_entry decode_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry decode_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_input_key {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site decode_mark before_database_calls a=true ->
decode_mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 input_key_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem input_key_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decode_mark p=true ->reached Qz1e.entry_call start p u ->
exists out,w2n sponge_frontier<=w2n out /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_input_key first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_input_key sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_input_key sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_input_key mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_input_key mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & HpOut & Stable).
destruct(Stable decode_mark (proj2 input_key_checks) p u T5 Mark) as(Val & Span).
destruct(ssz_initial_floor c d _ Mc (post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) SSZ)as(cur & Cursor & Bound & _).
unfold heap_ptr_at in Cursor;rewrite Ptr in Cursor;injection Cursor as <-.
exists out;split;[lia|split;[|exact(conj Val Span)]].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qzbc4.

Module Qzbc5.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Local Opaque guestAst evaluate_decls.
Import Qzbc3 Qzbc4 Qz927 Qzbbf Qz44f.
Theorem installed_decoder_descriptors input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base key fin,heap_ptr_at s base /\FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n base /\heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in has_word t(strlit "si")si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
destruct(input_key_workspace start s input_call M Base eq_refl At)as(key & Above & Startup & _ & high & Hp1 & Span).
unfold heap_ptr_at in Hp;rewrite Hp in Hp1;injection Hp1 as <-.
destruct(main_decoded_descriptors input start s t base scratch M At Hp Sc Low ltac:(lia) Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D))Run)as(fin & Ht & Hcap & Si & Obj & Layout).
exists base,key,fin;cbn zeta;split;[exact Hp|split;[exact Startup|split;[exact Above|split;[lia|split;[exact Ht|split;[exact Hcap|exact(conj Si(conj Obj Layout))]]]]]].
Qed.
End Qzbc5.

Module Qzbc6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz77f.
Import Qz876 Qz7c5 Qz7fa.
Example setup_excluded_callers:forallb(excluded_entry tail_marker outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition setup_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->tail_marker p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma setup_crosses_sequence a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->
setup_crosses_decoder b ->setup_crosses_decoder(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_declaration k sh e b:setup_crosses_decoder b ->setup_crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_allocation k sh args b:tail_marker(DecCall k sh(strlit "alloc")args b)=false ->
setup_crosses_decoder b ->setup_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_input:setup_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_setup_crosses_decoder:setup_crosses_decoder(function_body guestFn_main).
Proof. repeat first[exact setup_crosses_input|apply setup_crosses_sequence;[reflexivity|reflexivity|]|apply setup_crosses_allocation;[reflexivity|]|apply setup_crosses_declaration]. Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.


Lemma setup_runs_payload_hash {F}(c u:state 64 F) p si low:
mapped c ->has_word c(strlit "si")si ->allocated_through low(globals c) ->
reached after_decode c p u ->tail_marker p=true ->
exists h t root,has_word h(strlit "si")si /\has_word h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\heap_ptr_at h(heap_next root(n2w 32)) /\w2n root+32<=w2n(heap_next root(n2w 32)) /\
w2n(heap_next root(n2w 32))<=w2n heap_limit /\reached after_decode c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached verify_call t p u.
Proof.
intros M Si (root & Ptr & Low & Fit) Path Mark;pose proof(proj1 M) as C.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold after_decode in Edge;inversion Edge;subst.
- match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl) as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(excluded_reach _ _ setup_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick) end.
injection Args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v C eq_refl Run) as(r & Hp & Room & Ceiling & -> & Mem & G) end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r)) in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(heap_next root(n2w 32))) in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st) in * end.
assert(Here:reached after_decode c hash_then_verify h) by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u) in Tail.
assert(Ch:code h=guest_table) by exact(path_code _ _ C _ _ Here).
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(excluded_reach _ _ setup_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply bind_same|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End Qzbc6.

Module Qzbc7.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz876 Qz7cb Qzbc6.
Definition setup_forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F) p si,code s=guest_table ->has_word s(strlit "si")si ->
reached q s p u ->tail_marker p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma setup_forwards_attempt_here:setup_forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma setup_forwards_decl k sh e q:k<>strlit "si" ->setup_forwards_attempt_input q ->setup_forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply bind_other;assumption) Tail Mark) end.
Qed.
Lemma setup_forwards_left q rest:tail_marker(Seq q rest)=false ->excludes_site tail_marker outside_array_callers rest=true ->
setup_forwards_attempt_input q ->setup_forwards_attempt_input(Seq q rest).
Proof.
intros Off Ex Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma setup_forwards_entry {F} f child sh (s u:state 64 F) si pc ls rt p:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->setup_forwards_attempt_input child ->
code s=guest_table ->has_word s(strlit "si")si ->Qz81.entry_call s f [loc "si"] pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->tail_marker p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si (vs & Args & Look & _) Tail Mark;cbn [extra.OPT_MMAP loc eval] in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark) end.
Qed.
Lemma setup_forwards_handler dst tag key handler f child sh:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->setup_forwards_attempt_input child ->
excludes_site tail_marker outside_array_callers handler=true ->
setup_forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler)))) f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply setup_forwards_entry;eassumption|pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma setup_forwards_binding key sh f child rt q:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,rt)) ->setup_forwards_attempt_input child ->
tail_marker(DecCall key sh f [loc "si"]q)=false ->excludes_site tail_marker outside_array_callers q=true ->
setup_forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply setup_forwards_entry;eassumption|pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.

Lemma setup_forwards_attempt_l1:setup_forwards_attempt_input(function_body guestFn_attempt_l1).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_here|reflexivity].
Qed.
Lemma setup_forwards_attempt_l2:setup_forwards_attempt_input(function_body guestFn_attempt_l2).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l1|reflexivity].
Qed.
Lemma setup_forwards_attempt_l3:setup_forwards_attempt_input(function_body guestFn_attempt_l3).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l2|reflexivity].
Qed.
Lemma setup_forwards_attempt_l4:setup_forwards_attempt_input(function_body guestFn_attempt_l4).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l3|reflexivity].
Qed.
Lemma setup_forwards_attempt_l5:setup_forwards_attempt_input(function_body guestFn_attempt_l5).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l4|reflexivity].
Qed.
Lemma setup_forwards_attempt_l6:setup_forwards_attempt_input(function_body guestFn_attempt_l6).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l5|reflexivity].
Qed.
Lemma setup_forwards_attempt_l7:setup_forwards_attempt_input(function_body guestFn_attempt_l7).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l6|reflexivity].
Qed.
Lemma setup_forwards_verify_stateless_new_payload:setup_forwards_attempt_input(function_body guestFn_verify_stateless_new_payload).
Proof.
do 2 (apply setup_forwards_decl;[discriminate|]).
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l7|reflexivity].
Qed.
Lemma setup_forwards_verify_call:setup_forwards_attempt_input verify_call.
Proof.
eapply setup_forwards_binding with(child:=function_body guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact setup_forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qzbc7.

Module Qzbc8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz796 Qz817 Qz799 Qz78c Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz173 Qz4f5 Qz55 Qz7 Qzd Qz8f.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_offset_check:prog 64:=discard "ssz_check_offsets"
[Var Global(strlit "ssz_offs");Const(n2w 3);Const(n2w 12);loc "wlen"].

Lemma checked_witness_offset_cells {F}(s t:state 64 F) scratch len:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "wlen")len ->
evaluate(witness_offset_check,s)=(None,t) ->
exists w1 w2,memory t scratch=panSem.Word(n2w 12) /\
memory t(scratch+n2w 8)%w=panSem.Word w1 /\
memory t(scratch+n2w 16)%w=panSem.Word w2 /\
12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
locals t=locals s /\globals t=globals s.
Proof.
intros C Sc Len Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Sc,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some
([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(checked_first_ssz_offset entry u scratch (n2w 12)(n2w 3)val C
eq_refl eq_refl eq_refl ltac:(discriminate) Call)as First.
destruct(installed_ssz_offset_order entry u scratch (n2w 12)len 3 0 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(w0 & w1 & W0 & W1 & FirstOrder).
destruct(installed_ssz_offset_order entry u scratch (n2w 12)len 3 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(a & w2 & A & W2 & NextOrder).
destruct(installed_ssz_offset_range entry u scratch (n2w 12)len 3 2 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(b & B & Last).
change(memory s scratch=panSem.Word(n2w 12))in First.
change(memory s(scratch+n2w 0)%w=panSem.Word w0)in W0.
rewrite(proj1 WORD_ADD_0),First in W0;injection W0 as <-.
change(memory s(scratch+n2w 8)%w=panSem.Word w1)in W1.
change(memory s(scratch+n2w 8)%w=panSem.Word a)in A.
rewrite W1 in A;injection A as <-.
change(memory s(scratch+n2w 16)%w=panSem.Word w2)in W2.
change(memory s(scratch+n2w 16)%w=panSem.Word b)in B.
rewrite W2 in B;injection B as <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) offsets eq_refl entry u _ C Call)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory u=memory s)in Mem.
pose proof(f_equal snd Frame)as G;change(globals u=globals s)in G.
exists w1,w2;cbn [memory globals locals set_locals];rewrite Mem.
exact(conj First(conj W1(conj W2(conj FirstOrder(conj NextOrder(conj (proj2 Last)(conj eq_refl G))))))).
Qed.

Lemma witness_subrange (base width start stop:word 64) lo hi:
lo<=w2n base ->w2n base+w2n width<=hi ->hi<dimword 64 ->
w2n start<=w2n stop ->w2n stop<=w2n width ->
lo<=w2n(base+start)%w /\w2n(base+start)%w+w2n(stop-start)%w<=hi.
Proof.
intros L H Fit Order Bound.
assert(Sum:w2n(base+start)%w=w2n base+w2n start).
{ rewrite <-(n2w_w2n start)at 1;apply frame_slot_offset;lia. }
rewrite Sum,word_sub_w2n by(apply WORD_LS;exact Order);lia.
Qed.
End Qzbc8.

Module Qzbc9.
Import Base.
Import words.
Import extra.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzbc8 Qz7b1 Qze6 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz7 Qzd Qz4d Qz1c6 Qz1c5 Qzd4 Qz7b0 Qz7a5 Qz78c Qz67 Qz81.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_storage_binding:=match find_binding(strlit "st0")input_witness_fields with
|Some p=>p|None=>panLang.Skip end.

Definition witness_scratch_slot (off:N):exp 64:=
if off=?0 then Var Global(strlit "ssz_offs")
else Op asm.Add[Var Global(strlit "ssz_offs");Const(n2w off)].

Definition witness_offset_reads:prog 64:=
Dec(strlit "w0")One(panLang.Load One(witness_scratch_slot 0))
(Dec(strlit "w1")One(panLang.Load One(witness_scratch_slot 8))
(Dec(strlit "w2")One(panLang.Load One(witness_scratch_slot 16))witness_storage_binding)).

Definition witness_checked_tail:=Seq witness_offset_check witness_offset_reads.

Local Lemma loaded_witness_scratch_slot {F}(s:state 64 F) scratch off v w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
memory s(scratch+n2w off)%w=panSem.Word w ->
eval s(panLang.Load One(witness_scratch_slot off))=Some v ->
v=ValWord w.
Proof.
intros Sc Cell Run.
assert(A:eval s(witness_scratch_slot off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold witness_scratch_slot;destruct(N.eqb_spec off 0) as[->|NZ].
- cbn [eval];rewrite Sc,(proj1 WORD_ADD_0);reflexivity.
- cbn [eval extra.OPT_MMAP];rewrite Sc.
change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(scalar_load_word _ _ _ Run)as(x & ->).
pose proof(read_cell_word _ _ _ _ A Run)as E;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem returning_checked_witness_offsets {F}(s t:state 64 F) scratch len ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "wlen")len ->
evaluate(witness_checked_tail,s)=(Some(panSem.Return ret),t) ->
exists w1 w2 (entry final:state 64 F),
has_word entry(strlit "w0")(n2w 12) /\has_word entry(strlit "w1")w1 /\
has_word entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
(forall key w,key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
has_word s key w ->has_word entry key w) /\
globals entry=globals s /\code entry=guest_table /\
evaluate(witness_storage_binding,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start witness_checked_tail s ->
reached root start witness_storage_binding entry).
Proof.
intros C Sc Len Run.
unfold witness_checked_tail in Run.
destruct(returning_sequence witness_offset_check _ _ _ _ eq_refl Run)as(u & Check & Read).
destruct(checked_witness_offset_cells s u scratch len C Sc Len Check)
as(w1 & w2 & Z & A & B & L & M & R & Local & G).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
unfold witness_offset_reads in Read.
destruct(returned_decl _ _ _ _ _ _ _ Read)as(v0 & u0 & V0 & Read0 & ->).
rewrite <-(proj1 WORD_ADD_0 scratch) in Z.
pose proof(loaded_witness_scratch_slot u scratch 0 v0 (n2w 12) Su Z V0)as ->.
set(enter0:=set_var(strlit "w0")(ValWord(n2w 12))u)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read0)as(v1 & u1 & V1 & Read1 & ->).
pose proof(loaded_witness_scratch_slot enter0 scratch 8 v1 w1 Su A V1)as ->.
set(enter1:=set_var(strlit "w1")(ValWord w1)enter0)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read1)as(v2 & last & V2 & Rest & ->).
pose proof(loaded_witness_scratch_slot enter1 scratch 16 v2 w2 Su B V2)as ->.
set(entry:=set_var(strlit "w2")(ValWord w2)enter1)in *.
exists w1,w2,entry,last.
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]|].
split;[apply bind_other;[discriminate|apply bind_same]|].
split;[apply bind_same|].
split;[exact L|split;[exact M|split;[exact R|]]].
split.
{ intros key w W0 W1 W2 Old;apply bind_other;[congruence|apply bind_other;[congruence|]].
apply bind_other;[congruence|unfold has_word;rewrite Local;exact Old]. }
split;[exact G|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C)|]].
split;[exact Rest|split;[reflexivity|split;[reflexivity|]]].
intros root start At.
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V2 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V1 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V0 eq_refl)].
eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Check)].
Qed.
End Qzbc9.

Module Qzbca.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzbc9 Qzbc8 Qz7b1 Qz7a5 Qz796 Qz7b0 Qz1c6 Qz544 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz7 Qzd Qz4d Qz42 Qz8f Qz5f3 Qz365 Qzdf Qz81.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition scanned_witness_offsets := match input_witness_fields with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq (While _ (Seq(Store _ (Op _ args))_))_))))=>args
|_=>[]end.

Local Lemma witness_fields_shape:input_witness_fields=
Dec(strlit "wp")One(Op Add[loc "p";loc "o_wit"])
(Dec(strlit "wlen")One(Op Sub[loc "len";loc "o_wit"])
(Seq(If(Cmp Lower(loc "wlen")(Const(n2w 12)))(discard "ssz_fail"[Const(n2w 82)])panLang.Skip)
(Dec(strlit "i")One(Const(n2w 0))(Seq(witness_scan scanned_witness_offsets)witness_checked_tail)))).
Proof. reflexivity. Qed.

Theorem returning_witness_storage_entry {F}(s t:state 64 F) (data bytes offset scratch hp:word 64) lo hi ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+24<=w2n hp ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<dimword 64 ->
w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
has_word s(strlit "o_wit")offset ->
evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
exists wp wlen w1 w2 (entry final:state 64 F),
has_word entry(strlit "wp")wp /\has_word entry(strlit "wlen")wlen /\
has_word entry(strlit "w0")(n2w 12) /\has_word entry(strlit "w1")w1 /\
has_word entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n wlen /\
lo<=w2n wp /\w2n wp+w2n wlen<=hi /\
(forall key w,key<>strlit "wp" ->key<>strlit "wlen" ->key<>strlit "i" ->
key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
has_word s key w ->has_word entry key w) /\
globals entry=globals s /\code entry=guest_table /\
evaluate(witness_storage_binding,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start input_witness_fields s ->
reached root start witness_storage_binding entry).
Proof.
intros C Sc Gap L R Fit Bound P Len Offset Run;rewrite witness_fields_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vp & up & VP & RP & ->).
pose proof VP as VPtr.
cbn [loc eval extra.OPT_MMAP]in VP;rewrite P,Offset in VP.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some vp)in VP.
rewrite(proj1 WORD_ADD_0)in VP;injection VP as <-.
set(p_entry:=set_var(strlit "wp")(ValWord(data+offset)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ RP)as(vl & ul & VL & RL & ->).
assert(P_Local:forall k w,k<>strlit "wp" ->has_word s k w ->has_word p_entry k w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
pose proof VL as VLen.
cbn [loc eval extra.OPT_MMAP]in VL.
rewrite(P_Local (strlit "len") bytes ltac:(discriminate) Len),
(P_Local (strlit "o_wit") offset ltac:(discriminate) Offset)in VL.
change(Some(ValWord(bytes-offset)%w)=Some vl)in VL;injection VL as <-.
set(l_entry:=set_var(strlit "wlen")(ValWord(bytes-offset)%w)p_entry)in *.
destruct(returning_sequence (If(Cmp Lower(loc "wlen")(Const(n2w 12)))
(discard "ssz_fail"[Const(n2w 82)])panLang.Skip) _ l_entry ul ret eq_refl RL)
as(checked & Guard & Scan).
pose proof Guard as Passed.
pose proof(normal_ssz_failure_guard l_entry checked _ _ C Guard)as Zero.
rewrite(if_zero _ _ _ _ Zero),evaluate_eqn in Guard;injection Guard as <-.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(v & whole & [= <-] & LoopTail & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))l_entry)in *.
assert(No:@return_spec F (fun _=>False)(witness_scan scanned_witness_offsets)).
{ apply while_return_spec;intros x y w Bad.
exact(ordinary_or_raise_sound (scratch_row scanned_witness_offsets) eq_refl _ _ _ Bad). }
destruct(seq_return_after _ _ _ _ _ No LoopTail)as(checked & Loop & Tail).
destruct(scratch_scan_frame scanned_witness_offsets 3 scratch hp 0 init checked Sc
ltac:(apply bind_same) ltac:(lia) ltac:(lia) Gap Loop)as(_ & G).
assert(Frame:forall k w,k<>strlit "i" ->has_word l_entry k w ->has_word checked k w).
{ intros k w Ne W.
assert(Q:Qz42.framed k(witness_scan scanned_witness_offsets)=true).
{ change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity. }
unfold has_word;rewrite(Qz42.framed_sound k _ Q _ _ _ Loop Logic.I).
apply bind_other;[congruence|exact W]. }
assert(Wp:has_word checked(strlit "wp")(data+offset)%w)
by(apply Frame;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Wl:has_word checked(strlit "wlen")(bytes-offset)%w)
by(apply Frame;[discriminate|apply bind_same]).
assert(ScG:FLOOKUP(globals checked)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
destruct(returning_checked_witness_offsets checked whole scratch (bytes-offset)%w ret
(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) ScG Wl Tail)
as(w1 & w2 & entry & final & W0 & W1 & W2 & E1 & E2 & E3 & Keeps & G' & C' & Site & Mem & GEnd & Reaches).
exists(data+offset)%w,(bytes-offset)%w,w1,w2,entry,final.
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wp]|].
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wl]|].
split;[exact W0|split;[exact W1|split;[exact W2|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
destruct(witness_subrange data bytes offset bytes lo hi L R Fit Bound (N.le_refl _))as(Left & Right).
split;[exact Left|split;[exact Right|]].
split.
{ intros k w WP WL I O0 O1 O2 W;apply Keeps;[exact O0|exact O1|exact O2|].
apply Frame;[exact I|apply bind_other;[congruence|exact(P_Local k w WP W)]]. }
split;[exact(eq_trans G' G)|split;[exact C'|split;[exact Site|split;[exact Mem|split;[exact GEnd|]]]]].
intros root start At;apply Reaches.
rewrite witness_fields_shape in At.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Loop)].
eapply reached_child;[|exact(dec_run (strlit "i") One(Const(n2w 0))
(Seq(witness_scan scanned_witness_offsets)witness_checked_tail)l_entry(ValWord(n2w 0))eq_refl eq_refl)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Passed)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ VLen eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ _ _ _ _ _ VPtr eq_refl)].
Qed.
End Qzbca.

Module Qzbcb.
Import Base.
Import words.
Import lemmas.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz67 Qz1 Qzd4 Qz50 Qz313 Qz1c5 Qz4f7 Qz3 Qz5 Qz3b5 Qzef Qz81 Qz173 Qz54.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition storage_root_body:=function_body guestFn_ws_storage_root_of.
Definition optional_account_body:=function_body guestFn_ws_get_account_optional.
Definition account_root_address:exp 64:=Op Add[Var Local(strlit "a");Const(n2w 40)].
Definition storage_root_tail:prog 64:=
Seq(If(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))
(panLang.Return(Var Global(strlit "empty_trie_root"))) Skip)
(panLang.Return(panLang.Load One account_root_address)).

Local Example storage_root_binding:storage_root_body=
DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]storage_root_tail.
Proof. reflexivity. Qed.

Local Lemma scalar_return_eval {F}(s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[destruct(_<=?_)|];intro E;try discriminate E;congruence.
Qed.

Lemma returning_storage_root_tail {F}(s t:state 64 F)a out:
has_word s(strlit "a")a ->
evaluate(storage_root_tail,s)=(Some(panSem.Return out),t) ->
memory t=memory s /\
(a=n2w 1 /\eval s(Var Global(strlit "empty_trie_root"))=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\gas_cell s a 40=panSem.Word root).
Proof.
intros Account E.
assert(G:eval s(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))=
Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Account;reflexivity. }
unfold storage_root_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E.
destruct(bool_decide(a=n2w 1))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
destruct(evaluate(panLang.Return(Var Global(strlit "empty_trie_root")),s))as[[r|]u]eqn:R.
+ rewrite E in R.
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ R))as Mem.
exact(conj Mem(or_introl(conj C(scalar_return_eval _ _ _ _ R)))).
+ rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval s(Var Global(strlit "empty_trie_root")));try destruct(_<=?_);discriminate R.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
pose proof(scalar_return_eval _ _ _ _ E)as Value.
destruct(scalar_load_word _ _ _ Value)as(root & ->).
destruct(loaded_value_address _ _ _ Value)as(addr & Addr & _ & Word).
assert(At:eval s account_root_address=Some(ValWord(a+n2w 40)%w)).
{ unfold account_root_address;cbn[eval extra.OPT_MMAP];rewrite Account.
change(Some(ValWord(a+(n2w 40+n2w 0))%w)=Some(ValWord(a+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite At in Addr;injection Addr as <-.
split;[exact(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ E))|right].
split;[intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence|].
exists root;exact(conj eq_refl Word).
Qed.

Local Transparent guest_table.
Local Example optional_account_lookup:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_storage_root_from_account {F}(s t:state 64 F) out:
code s=guest_table ->
evaluate(storage_root_body,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F)a,
state_frame entry=state_frame s /\
evaluate(optional_account_body,entry)=(Some(panSem.Return(ValWord a)),done) /\
memory t=memory done /\
(a=n2w 1 /\FLOOKUP(globals done)(strlit "empty_trie_root")=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\gas_cell done a 40=panSem.Word root).
Proof.
intros C E;rewrite storage_root_binding in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Exec))as(a & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C optional_account_lookup Look)as ->.
set(in_tail:=set_var(strlit "a")(ValWord a)(set_locals(locals s)done))in Next.
assert(A:has_word in_tail(strlit "a")a)
by(unfold in_tail,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_storage_root_tail in_tail last a out A Next)as(Mem & Choice).
exists(set_locals ls(dec_clock s)),done,a;exact(conj eq_refl(conj Exec(conj Mem Choice))).
Qed.
End Qzbcb.

Module Qzbcc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Definition decode_args:list(exp 64):=[RField 1(Var Local(strlit "leaf"));RField 2(Var Local(strlit "leaf"));Var Local(strlit "a")].
Definition decode_call:=Call(Some(None,None))(strlit "decode_account_from_leaf")decode_args.
Definition decode_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_account_from_leaf")|_=>false end.
Definition decode_tail:prog 64:=panLang.Return(Var Local(strlit "a")).
Definition decode_seq:=Seq decode_call decode_tail.
Definition decode_bind:=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]decode_seq.
Definition decode_seq_mark(p:prog 64):=match p with Seq a _=>decode_site a|_=>false end.
Definition decode_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>decode_seq_mark b|_=>false end.
Example decode_sources:sole_parent decode_site decode_seq /\sole_parent decode_seq_mark decode_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example decode_alloc_sources:forallb(excluded_entry decode_bind_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry decode_bind_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque decode_tail.
Lemma account_decode_destination {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start decode_call s ->exists dst,has_word s(strlit "a")dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 decode_sources) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq decode_call decode_tail) mid decode_call s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 decode_sources) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap decode_bind_mark (proj1 decode_alloc_sources) (proj2 decode_alloc_sources)
eq_refl eq_refl eq_refl start en decode_bind M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold decode_bind in Step;inversion Step;subst;
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 56) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 56:word 64)) with 56 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.

Theorem reached_decode_output {F}(start s:state 64 F) p args b ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter.
assert(Mark:decode_site p=true) by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) At Mark)as ->.
destruct(account_decode_destination start s M Base At)as(dst & A & End).
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|exact End].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.
End Qzbcc.

Module Qzbcd.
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
Import alignment.
Import Qz17a Qz17b Qzfd Qz81 Qz44a.
Import Qz622.
Import Qza0 Qz42.
Definition zero_lane byte k:prog 64:=if byte:bool then StoreByte (copy_address k) (Const(n2w 0)) else Store (copy_address k) (Const(n2w 0)).
Inductive zero_block (d:N):prog 64->Prop:=
| zero_advance:zero_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| zero_write byte k tail:k<d -> zero_block d tail -> zero_block d (Seq(zero_lane byte k) tail).
Ltac check_zero_block:=first [apply zero_advance|
lazymatch goal with |-zero_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (zero_write _ true k)
| |-zero_block _ (Seq (StoreByte _ _) _)=>apply (zero_write _ true 0)
| |-zero_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (zero_write _ false k)
| |-zero_block _ (Seq (Store _ _) _)=>apply (zero_write _ false 0) end;[lia|check_zero_block]].
Theorem reached_zero_block {F} d p:zero_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [zero_lane single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.

Definition bounded_prefix {F} dst size addr p:=
(forall s t:state 64 F,copy_cursor s dst size ->evaluate(p,s)=(None,t) ->copy_cursor t dst size) /\
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s).
Import Qz362.
Lemma zero_keeps_slot {F} d p:zero_block d p ->store_body p=true ->@keeps_slot F (strlit "dst")p.
Proof.
induction 1;intro Ordinary.
- apply framed_sound;reflexivity.
- intros s t r E Flow;pose proof(stores_finish _ s Ordinary)as Done;rewrite E in Done.
destruct r as[[| | | | | | ]|];try contradiction.
destruct(seq_done _ _ _ _ E)as(u & Put & Tail).
assert(L:locals u=locals s) by(destruct byte;[exact(store_byte_locals _ _ _ _ Put)|exact(proj1(store_keeps_bindings _ _ _ _ Put))]).
rewrite <-(L);apply(IHzero_block ltac:(destruct byte;exact Ordinary) u t None Tail Logic.I).
Qed.
Lemma zero_loop_footprint {F} dst size addr full d p:
zero_block d p ->chunk_checked(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@bounded_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t (x & Bound & Cur & D) E.
pose proof(chunk_segment (strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur) as End.
rewrite E in End;exists(chunk_end x size d);split;[apply chunk_end_le,Bound|split;[exact(proj2 End eq_refl)|]].
unfold has_word;rewrite(while_keeps_slot _ _ _ (zero_keeps_slot d p Shape Ordinary) s t None E Logic.I);exact D. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_zero_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Lemma bounded_seq {F} dst size addr p q:@bounded_prefix F dst size addr p ->
@bounded_prefix F dst size addr q ->@bounded_prefix F dst size addr(Seq p q).
Proof.
intros(L & A)(R & B);split.
- intros s t C E;destruct(seq_done _ _ _ _ E)as(u & U & T);exact(R u t (L s u C U) T).
- intros s C;apply safe_write_seq;[exact(A s C)|intros u U;exact(B u (L s u C U))].
Qed.
Lemma bounded_if {F} dst size addr g p:@bounded_prefix F dst size addr p ->@bounded_prefix F dst size addr(If g p Skip).
Proof.
intros(L & A);split.
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(L s t C E)|rewrite evaluate_eqn in E;injection E as <-;exact C].
- intros s C;apply safe_write_if;[exact(A s C)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma bounded_tail {F} dst size addr p q:@bounded_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(L & A) R s Cur;apply safe_write_seq;[exact(A s Cur)|intros u E;exact(R u (L s u Cur E))]. Qed.
Theorem memzero_reached_writes {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->table_writes_separate(function_body guestFn_memzero)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") zero_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(bounded_tail dst size addr).
2:{ apply bounded_tail;[|apply bounded_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(zero_loop_footprint dst size addr true 8)|apply(zero_loop_footprint dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply bounded_if,bounded_seq.
all:first [apply(zero_loop_footprint dst size addr true 32)|apply(zero_loop_footprint dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qzbcd.

Module Qzbce.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Definition account_output_key:=strlit "acct_out".
Definition decoder_body:=function_body guestFn_decode_account_from_leaf.
Definition account_field (offset:N):exp 64:=Op Add [Var Local account_output_key;Const(n2w offset)].
Definition clear_balance_args:=[account_field 8;Const(n2w 32)].
Definition clear_balance:prog 64:=Call(Some(None,None))(strlit "memzero")clear_balance_args.
Definition account_output_site(p:prog 64):=match p with
|Store(Op Add [Var Local k;Const _]) _=>bool_decide(k=account_output_key)
|Call _ f [Op Add [Var Local k;Const _];Const _]=>bool_decide(k=account_output_key)&&bool_decide(f=strlit "memzero")
|_=>false end.
Definition decode_children:=Eval vm_compute in grow_preparation 12(source_callees decoder_body).
Definition decode_child f:=existsb(fun g=>bool_decide(f=g))decode_children.
Example decode_output_sites:forallb(excluded_entry account_output_site decode_child)(functions guestAst)=true /\
local_path_check account_output_key decode_child account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition caught_item:=catch_rlp_code 20 (strlit "it")(strlit "rlp_decode_fully")[Var Local(strlit "p");Var Local(strlit "n")].
Example caught_excludes_output:excludes_site account_output_site decode_child caught_item=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque account_tail guest_table.
Lemma normal_caught_output {F}(s u:state 64 F):code s=guest_table -> evaluate(caught_item,s)=(None,u) ->
FLOOKUP(locals u)account_output_key=FLOOKUP(locals s)account_output_key.
Proof.
intros C E;unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:R;[destruct r|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;unfold account_output_key;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
exfalso;eapply mpt_fail_cannot_finish;[|exact E|exact Logic.I];exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
Qed.
Lemma descend_output_decl {F} name sh e body(s u:state 64 F) q:
reached(Dec name sh e body)s q u ->account_output_site q=true ->
exists v,reached body (set_var name v s) q u.
Proof.
intros At Mark;destruct(reach_first _ _ _ _ At)as[(<- & _)|(p & en & Edge & More)];[discriminate|].
inversion Edge;subst;eauto.
Qed.
Theorem decoder_output_local {F}(s u:state 64 F) q:
code s=guest_table ->reached decoder_body s q u ->account_output_site q=true ->
FLOOKUP(locals u)account_output_key=FLOOKUP(locals s)account_output_key.
Proof.
intros C At Mark;unfold decoder_body in At.
destruct(descend_output_decl _ _ _ _ _ _ _ At Mark)as(it & A).
destruct(descend_output_decl _ _ _ _ _ _ _ A Mark)as(e & B).
set(en:=set_var(strlit "e")e(set_var(strlit "it")it s)) in *.
change(reached(Seq caught_item account_tail)en q u)in B.
destruct(reach_first _ _ _ _ B)as[(<- & _)|(p & z & Edge & More)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 decode_output_sites) _ en _ _ C caught_excludes_output More);congruence.
- lazymatch goal with E:evaluate(_,_)=_ |- _=>rename E into Prefix end.
rewrite(checked_local_at_site _ _ _ account_tail z (proj1 decode_output_sites) (eq_trans(evaluate_code_invariant _ _ _ _ Prefix) C)
(proj2 decode_output_sites) _ _ More Mark),(normal_caught_output en z C Prefix).
unfold en,account_output_key;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzbce.

Module Qzbcf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbce Qzbcd Qz622.
Example decoder_code:FLOOKUP guest_table(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma initialized_output_site {F}(start s u:state 64 F) p args b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->account_output_site q=true ->
exists dst,has_word u account_output_key dst /\w2n dst+56<=scratchStart.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(reached_decode_output start s p args b ls rt M Base At Here Enter)as(dst & Ptr & Fit).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
exists dst;split;[unfold has_word;rewrite(decoder_output_local (set_locals ls(dec_clock s)) u q C Visit Mark);exact Ptr|exact Fit].
Qed.
Lemma account_field_eval {F}(s:state 64 F) dst off:
has_word s account_output_key dst -> eval s(account_field off)=Some(ValWord(dst+n2w off)%w).
Proof.
intro Ptr;unfold account_field;cbn [eval extra.OPT_MMAP];rewrite Ptr.
change(Some(ValWord(dst+(n2w off+n2w 0))%w)=Some(ValWord(dst+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Opaque guest_table function_body.
Theorem decoder_clear_writes {F}(start s u:state 64 F) p args b ls rt body loc sh addr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))clear_balance u ->
Qz81.entry_call u(strlit "memzero")clear_balance_args body loc sh ->
scratchStart<=w2n addr ->table_writes_separate body(set_locals loc(dec_clock u))addr.
Proof.
intros M Base At Here Enter Visit Clear Floor.
destruct(initialized_output_site _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(dst & Ptr & Fit).
destruct Clear as(vs & Args & Look & Tick).
cbn[clear_balance_args extra.OPT_MMAP]in Args;rewrite(account_field_eval u dst 8 Ptr) in Args;injection Args as <-.
assert(C:code u=guest_table) by exact(path_code b (set_locals ls(dec_clock s)) (path_code _ _ (proj1 M) _ _ At) _ _ Visit).
rewrite C in Look.
unfold lookup_code in Look.
rewrite memzero_lookup_region in Look.
lazymatch type of Look with (if ?guard then _ else _)=_=>destruct guard eqn:Ok end;[|discriminate Look].
injection Look as Program Locals Shape.
subst body loc sh.
apply(memzero_reached_writes _ (dst+n2w 8)%w 32 addr);try reflexivity.
rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
Theorem decoder_scalar_field_misses {F}(start s u:state 64 F) p args b ls rt off e addr dst (v:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(account_field off)e)u ->
off+8<=56 ->scratchStart<=w2n addr ->eval u(account_field off)=Some(ValWord dst) ->
misses_words addr dst(flatten(ValWord v)).
Proof.
intros M Base At Here Enter Visit Small Floor Read.
destruct(initialized_output_site _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit eq_refl)as(out & Ptr & Fit).
rewrite(account_field_eval u out off Ptr)in Read;injection Read as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64) with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia);lia.
Qed.
End Qzbcf.

Module Qzbd0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbcb Qzbcc Qzbce Qzbcf Qz4f7 Qz67 Qz1 Qza1 Qz4f Qz173 Qzef Qz389 Qz3 Qz5 Qz54.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_leaf_value present ptr len:panSem.v 64:=
panSem.RStruct[ValWord present;ValWord ptr;ValWord len].
Definition missing_account_guard:exp 64:=Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)).
Definition optional_account_tail:prog 64:=Seq(If missing_account_guard(panLang.Return(Const(n2w 1)))Skip)decode_bind.
Local Example optional_account_binding:optional_account_body=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]optional_account_tail.
Proof. reflexivity. Qed.

Local Lemma account_leaf_binding_shape {F}(s t z:state 64 F) out args p ls rt rv:
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "ws_account_leaf")args=Some(p,(ls,rt)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists present ptr len,rv=witness_leaf_value present ptr len.
Proof.
intros Run Args Look Exec;rewrite optional_account_binding,evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Args,Look in Run;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Exec in Run.
destruct(_&&_)%bool eqn:Shape in Run;[|discriminate Run].
apply Bool.andb_true_iff in Shape as(Typed & _);apply bool_decide_spec in Typed.
destruct rv as[scalar|fields|tag fields];try discriminate Typed.
destruct fields as[|a[|b[|c[|d more]]]];try discriminate Typed.
cbn[shape_of]in Typed;injection Typed as X Y Z.
destruct(shaped_one a X)as(present & ->);destruct(shaped_one b Y)as(ptr & ->);destruct(shaped_one c Z)as(len & ->).
exists present,ptr,len;reflexivity.
Qed.

Local Lemma optional_guard_return {F}(s t:state 64 F) present ptr len out:
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(optional_account_tail,s)=(Some(panSem.Return out),t) ->
present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory s \/
present<>n2w 0 /\evaluate(decode_bind,s)=(Some(panSem.Return out),t).
Proof.
intros Leaf E.
assert(G:eval s missing_account_guard=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold missing_account_guard;cbn[eval];rewrite Leaf;reflexivity. }
unfold optional_account_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E;destruct(bool_decide(present=n2w 0))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;[|discriminate E].
injection E as <- <-;left;exact(conj C(conj eq_refl eq_refl)).
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact E].
Qed.

Local Transparent guest_table.
Local Example account_leaf_lookup:FLOOKUP guest_table(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_optional_account_uses_leaf {F}(s t:state 64 F)out:
code s=guest_table ->
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) present ptr len,
state_frame entry=state_frame s /\
evaluate(leaf_heap_body,entry)=(Some(panSem.Return(witness_leaf_value present ptr len)),done) /\
(present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory done \/
present<>n2w 0 /\exists (cut last:state 64 F),
FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len) /\
state_frame cut=state_frame done /\
evaluate(decode_bind,cut)=(Some(panSem.Return out),last) /\memory t=memory last).
Proof.
intros C E;pose proof E as Run;rewrite optional_account_binding in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(account_leaf_binding_shape s _ done out args body ls rt val Run Args Look Exec)as(present & ptr & len & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_leaf_lookup Look)as ->.
set(cut:=set_var(strlit "leaf")(witness_leaf_value present ptr len)(set_locals(locals s)done))in Next.
assert(L:FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold cut;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(optional_guard_return cut last present ptr len out L Next)as[Missing|(Present & Rest)].
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;exact(conj eq_refl(conj Exec(or_introl Missing))).
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;split;[reflexivity|split;[exact Exec|right;split;[exact Present|]]].
exists cut,last;exact(conj L(conj eq_refl(conj Rest eq_refl))).
Qed.

Theorem returning_decode_bound_leaf {F}(s t:state 64 F) present ptr len out:
code s=guest_table ->
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(decode_bind,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) dst value,
out=ValWord dst /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst) /\
globals entry=globals s |+ (strlit "heap_ptr",ValWord(heap_next dst(n2w 56))) /\
memory entry=memory s /\code entry=guest_table /\memaddrs entry=memaddrs s /\
(w2n dst<=w2n heap_limit ->w2n dst+56<=w2n(heap_next dst(n2w 56))) /\
w2n(heap_next dst(n2w 56))<=w2n heap_limit /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\has_word entry account_output_key dst /\
evaluate(decoder_body,entry)=(Some(panSem.Return value),done) /\memory t=memory done.
Proof.
intros C Leaf Bind;unfold decode_bind in Bind.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)
as(args & body & ls & rt & val & after & last & Args & Look & Alloc & Next & ->).
change(Some[ValWord(n2w 56:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocate_entry:=u)in Alloc end.
destruct(heap_alloc_return allocate_entry after (n2w 56) val C eq_refl Alloc)as(dst & Hp & Room & Limit & -> & Mem & G).
set(at_call:=set_var(strlit "a")(ValWord dst)(set_locals(locals s)after))in Next.
assert(Ca:code at_call=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
assert(A:has_word at_call(strlit "a")dst)
by(unfold at_call,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:FLOOKUP(locals at_call)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold at_call;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
unfold decode_seq,decode_call in Next.
destruct(call_then_return _ _ _ _ _ _ Next)
as(vals & dec & env & sh & value & done & Vals & Lookup & Run & Return).
unfold decode_args in Vals;cbn[extra.OPT_MMAP eval]in Vals;rewrite L,A in Vals;
change(Some[ValWord ptr;ValWord len;ValWord dst]=Some vals)in Vals;injection Vals as <-.
unfold lookup_code in Lookup;rewrite Ca,decoder_code in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
assert(Keep:has_word(set_locals(locals at_call)done)(strlit "a")dst)by exact A.
destruct(encoding_return _ _ (Var Local(strlit "a")) dst out Keep Return)as(-> & ->).
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in * end.
set(fields:=FEMPTY |+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len)
|+ (account_output_key,ValWord dst)).
assert(Env:locals entry=fields)by reflexivity.
assert(P:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry(strlit "n")len)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(D:has_word entry account_output_key dst)
by(unfold has_word;rewrite Env;unfold fields;rewrite FLOOKUP_UPDATE;reflexivity).
assert(Domain:memaddrs entry=memaddrs s)
by exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
exists entry,done,dst,value.
exact(conj eq_refl (conj Hp (conj G (conj Mem (conj Ca (conj Domain (conj Room (conj Limit (conj P (conj N (conj D (conj Run eq_refl)))))))))))).
Qed.
End Qzbd0.

Module Qzbd1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0 Qz3 Qz5 Qz1.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition trie_witness_span lo hi off (ptr len:word 64):Prop:=
off=160 /\len=n2w 0 \/lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_value_slices (lo hi:N)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;
holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
trie_witness_span lo hi off (theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' Keep H n off In At.
rewrite(Keep(n+n2w off)%w),(Keep(n+n2w(off+8))%w).
- exact(H n off In At).
- exists n,off;exact(conj In(conj At(or_intror eq_refl))).
- exists n,off;exact(conj In(conj At(or_introl eq_refl))).
Defined.

Definition trie_node_address off:exp 64:=Op Add[Var Local(strlit "node");Const(n2w off)].
Definition trie_node_read off:=panLang.Load One(trie_node_address off).
Definition trie_leaf_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 48;trie_node_read 56].
Definition trie_branch_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 160;Var Local(strlit "vl")].
Definition trie_miss_result:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].


Definition trie_walk_body:=function_body guestFn_trie_walk.




Local Lemma node_read_from_heap {F}(s:state 64 F) n off w:
has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord w) ->
memory s(n+n2w off)%w=panSem.Word w.
Proof.
intros LocalNode Read;destruct(loaded_value_address _ _ _ Read)as(addr & Value & _ & Word).
assert(A:eval s(trie_node_address off)=Some(ValWord(n+n2w off)%w)).
{ unfold trie_node_address;cbn[eval extra.OPT_MMAP];rewrite LocalNode.
change(Some(ValWord(n+(n2w off+n2w 0))%w)=Some(ValWord(n+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite A in Value;injection Value as <-;exact Word.
Qed.

Lemma trie_value_matches_heap {F}(s:state 64 F)lo hi kinds live n off ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->trie_value_offset(kinds n)=Some off ->has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord ptr) ->
eval s(trie_node_read(off+8))=Some(ValWord len) ->
(off<>160 \/len<>n2w 0) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L At N Key Len Nonempty;pose proof(Own n off L At)as Span.
change(trie_witness_span lo hi off (theWord(memory s(n+n2w off)%w))
(theWord(memory s(n+n2w(off+8))%w)))in Span.
rewrite(node_read_from_heap s n off ptr N Key),(node_read_from_heap s n (off+8) len N Len)in Span.
cbn[theWord]in Span.
destruct Span as[(Bad & Zero)|Fit];[tauto|exact Fit].
Qed.

Lemma evaluated_trie_value {F}(s:state 64 F) x y present ptr len:
eval s(panLang.RStruct[Const(n2w 1);x;y])=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\eval s x=Some(ValWord ptr) /\eval s y=Some(ValWord len).
Proof.
intro E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s x)as[a|]eqn:X;[|discriminate E].
destruct(eval s y)as[b|]eqn:Y;[|discriminate E].
change(Some(panSem.RStruct[ValWord(n2w 1);a;b])=Some(witness_leaf_value present ptr len))in E.
injection E as Tag P N;subst;repeat split;reflexivity.
Qed.

Theorem returned_trie_leaf_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=leaf_block ->has_word s(strlit "node")n ->
eval s trie_leaf_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N Read.
destruct(evaluated_trie_value s (trie_node_read 48) (trie_node_read 56) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 48)by(rewrite Kind;reflexivity).
assert(Nonempty:48<>160 \/len<>n2w 0)by(left;discriminate).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 48 ptr len Own L Offset N Ptr Len Nonempty).
Qed.

Theorem returned_trie_branch_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=branch_block ->has_word s(strlit "node")n ->
eval s(trie_node_read 168)=eval s(Var Local(strlit "vl")) ->len<>n2w 0 ->
eval s trie_branch_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N LenCell Nonzero Read.
destruct(evaluated_trie_value s (trie_node_read 160) (Var Local(strlit "vl")) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 160)by(rewrite Kind;reflexivity).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 160 ptr len Own L Offset N Ptr
(eq_trans LenCell Len) (or_intror Nonzero)).
Qed.
End Qzbd1.

Module Qzbd2.
Import Base.
Import words.
Import extra.
Import panLang.
Import panSem panProps.
Import Qz81 Qz17b Qze3.

Open Scope N_scope.
Local Opaque evaluate.

Fixpoint records_lexical_returns(p:prog 64):bool:=
match p with
| Seq x y|If _ x y=>records_lexical_returns x&&records_lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>records_lexical_returns q
| Skip|Assign _ _ _|Store _ _|panLang.Return _|Call(Some(None,None)) _ _=>true
| _=>false
end.

Fixpoint lexical_returns(p:prog 64):list(exp 64):=
match p with
| Seq x y|If _ x y=>lexical_returns x++lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>lexical_returns q
| panLang.Return e=>[e]
| _=>[]
end.

Theorem reaches_lexical_return {F}(p:prog 64)(s t:state 64 F)out:
records_lexical_returns p=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out.
Proof.
revert t out;change (forall t out,records_lexical_returns(fst(p,s))=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns(fst(p,s))) /\
reached(fst(p,s))(snd(p,s))(panLang.Return e)current /\eval current e=Some out).
pattern(p,s);apply(well_founded_induction eval_lt_wf).
clear p s;intros[p s] IH t out Check Run;cbn[fst snd]in *.
assert(Desc:forall q en,child_run p s q en ->records_lexical_returns q=true ->
(forall e,List.In e(lexical_returns q) ->List.In e(lexical_returns p)) ->
forall last,evaluate(q,en)=(Some(panSem.Return out),last) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out).
{ intros q en Step C In last E.
destruct(IH(q,en)(child_decreases _ _ _ _ Step)last out C E)as(e & current & Member & At & Value).
exists e,current;split;[exact(In e Member)|split;[|exact Value]].
eapply reached_trans;[exact(reached_child _ _ _ _ _ _ (reached_root p s) Step)|exact At]. }
clear IH;destruct p;cbn[records_lexical_returns]in Check;try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval s e)as[val|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate Run].
lazymatch type of Run with context[evaluate(p,?u)]=>set(entry:=u)in Run end.
destruct(evaluate(p,entry))as[r u]eqn:Tail;injection Run as Code _.
rewrite Code in Tail.
eapply Desc;[exact(dec_run _ _ _ _ _ _ V S)|exact Check|simpl;auto|exact Tail].
- destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| |]|],(eval s e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Check as[A B].
destruct(evaluate(p1,s))as[[code|]u]eqn:L.
+ injection Run as Code _;rewrite Code in L.
eapply Desc;[exact(seq_left_run p1 p2 s)|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact L].
+ eapply Desc;[exact(seq_right_run _ _ _ _ L)|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- apply Bool.andb_true_iff in Check as[A B].
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run e p1 p2 s w V)as Step.
destruct(negb _).
+ eapply Desc;[exact Step|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact Run].
+ eapply Desc;[exact Step|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
destruct(negb _)eqn:Z;[|discriminate Run].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
destruct(evaluate(p,dec_clock s))as[[code|]u]eqn:B.
+ destruct code;try discriminate Run.
* eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
* injection Run as <- _.
eapply Desc;[exact(while_body_run _ _ _ _ V Nz Clock)|exact Check|simpl;auto|exact B].
+ eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
- destruct o as[[[dest|][handler|]]|];try discriminate Check.
destruct(OPT_MMAP _ _);[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u];[destruct code|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
- destruct(OPT_MMAP _ _)as[args|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u]eqn:B;[destruct code|];try discriminate Run.
destruct(_&&_)%bool eqn:S;[|discriminate Run].
apply Bool.andb_true_iff in S as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(p,_))as[o next]eqn:Tail;injection Run as -> _.
eapply Desc;[eapply continuation_run;[exists args;eauto|exact B|exact X|exact Y]|exact Check|simpl;auto|exact Tail].
- destruct(eval s e)as[val|]eqn:E;[|discriminate Run].
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-.
exists e,s;split;[simpl;auto|split;[apply reached_root|exact E]].
Qed.
End Qzbd2.

Module Qzbd3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz9a Qz69 Qz313 Qzbd1 Qzbd0 Qz682 Qz67e Qz54.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bounded_witness_rows {F}(s:state 64 F) arr (count lo hi:N):Prop:=
forall i,i<count ->exists ptr len,descriptor s arr(n2w i)ptr len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_database_rows {F}(s:state 64 F) db arr count lo hi :=
outer_values s db (fun row=>exists i,i<count /\row=slice_address arr(n2w i)) /\
bounded_witness_rows s arr count lo hi.

Local Lemma return_expression_value {F}(s t:state 64 F)e out:
evaluate(panLang.Return e,s)=(Some(panSem.Return out),t) ->eval s e=Some out.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]eqn:E;[|discriminate].
destruct(_<=?_);[intros [= <- _];reflexivity|discriminate].
Qed.

Local Example database_get_decl:
FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],
(function_body guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_database_hit {F}(s t:state 64 F) db hash arr count lo hi ptr len:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(function_body guestFn_nodedb_lookup,s)=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),t) ->
exists i,i<count /\descriptor s arr (n2w i) ptr len /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C DB Hash [Values Rows] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & result & found & final & Args & Code & Get & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite DB,Hash in Args;injection Args as <-.
unfold lookup_code in Code;rewrite C,database_get_decl in Code.
destruct(_ && _)%bool;[injection Code as <- <- <-|discriminate Code].
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(get_return_frame entry found result C Get)as Frame.
destruct(lookup_return_value entry found result Get)
as[Miss|(at_hit & value & _ & _ & Hit)].
{ subst result.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail.
rewrite FLOOKUP_UPDATE in Tail.
change(evaluate(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]),
set_var(strlit "r")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals s)found))=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),final))in Tail.
pose proof(return_expression_value _ _ _ _ Tail)as Read;discriminate Read. }
subst result.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[NoneFound|Yes].
{ pose proof(return_expression_value _ _ _ _ NoneFound)as Read;discriminate Read. }
lazymatch type of Yes with evaluate(_,?st)=_=>set(current:=st) in * end.
pose proof(return_expression_value _ _ _ _ Yes)as Read.
destruct(evaluated_trie_value current _ _ _ _ _ Read)as(_ & P & N).
destruct(loaded_value_address _ _ _ P)as(row & Address & _ & WordP).
assert(Binding:FLOOKUP(locals current)(strlit "r")=
Some(panSem.RStruct[ValWord(n2w 1);value]))by
(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in Address;rewrite Binding in Address;injection Address as Pointer;subst value.
destruct(loaded_value_address _ _ _ N)as(pos & AddrN & _ & WordN).
cbn[eval extra.OPT_MMAP]in AddrN;rewrite Binding in AddrN.
change(Some(ValWord(row+(n2w 8+n2w 0))%w)=Some(ValWord pos))in AddrN.
rewrite(proj1 WORD_ADD_0)in AddrN;injection AddrN as LenCell;subst pos.
assert(Own:outer_values entry db(fun address=>exists i,i<count /\address=slice_address arr(n2w i)))by exact Values.
destruct(outer_hit_owned entry found db hash row _ C eq_refl eq_refl Own Get)as(i & I & ->).
destruct(Rows i I)as(p0 & n0 & [P0 N0] & Low & High).
change(memory(state_frame found)(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory(state_frame found)(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
rewrite Frame in WordP,WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word p0)in P0.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word n0)in N0.
rewrite WordP in P0;rewrite WordN in N0;injection P0 as <-;injection N0 as <-.
exists i;repeat split;assumption.
Qed.

Import Qzbd2.
Local Definition database_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition database_hit:exp 64:=panLang.RStruct[Const(n2w 1);
panLang.Load One(RField 1(Var Local(strlit "r")));
panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "r"));Const(n2w 8)])].

Lemma witness_database_result_shape {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value(n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=panSem.RStruct[ValWord(n2w 1);p;n].
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup) s t out eq_refl Run)
as(e & entry & In & _ & Value).
change(List.In e[database_miss;database_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Value as <-;reflexivity.
- right;unfold database_hit in Value.
lazymatch type of Value with eval _ (panLang.RStruct[_;?p;?n])=_=>
remember p as ptr_expr in Value;remember n as len_expr in Value end.
cbn[eval extra.OPT_MMAP]in Value.
destruct(eval entry ptr_expr)as[p|],(eval entry len_expr)as[n|];try discriminate Value.
exists p,n;injection Value as <-;reflexivity.
Qed.
End Qzbd3.

Module Qzbd4.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzbd3 Qz69 Qz4a.

Open Scope N_scope.

Local Lemma descriptor_cells_before_slot {F}(s t:state 64 F) arr count lo hi slot:
w2n arr+16*count<=w2n slot ->
bounded_witness_rows s arr count lo hi ->
(forall a,a<>slot ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Keep;[exact Cell| |].
- intro E;apply(f_equal w2n)in E.
rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
- intro E;apply(f_equal w2n)in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
Qed.

Lemma ssz_pointer_store_keeps_rows {F}(s t:state 64 F) arr i lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
bounded_witness_rows s arr i lo hi ->
(forall a,a<>slice_address arr(n2w i) ->memory t a=memory s a) ->
bounded_witness_rows t arr i lo hi.
Proof.
intros Fit Rows Keep;apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)));
[|exact Rows|exact Keep].
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by lia;lia.
Qed.

Theorem ssz_close_witness_row {F}(s t:state 64 F) arr p i begin finish lo hi:
w2n arr+16*(i+1)<=dimword 64 ->hi<dimword 64 ->
lo<=w2n p ->begin<=finish ->w2n p+finish<=hi ->
bounded_witness_rows s arr i lo hi ->
memory s(slice_address arr(n2w i))=panSem.Word(p+n2w begin)%w ->
memory t(slice_address arr(n2w i)+n2w 8)%w=panSem.Word(n2w(finish-begin)) ->
(forall a,a<>(slice_address arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->
bounded_witness_rows t arr(i+1)lo hi.
Proof.
intros Fit Limit L Sorted R Rows Pending Length Keep.
assert(LengthAddress:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by lia;lia. }
assert(Older:bounded_witness_rows t arr i lo hi)
by(apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)+n2w 8)%w);
[rewrite LengthAddress;lia|exact Rows|exact Keep]).
intros j J;destruct(N.eq_dec j i)as[->|Different];[|apply Older;lia].
exists(p+n2w begin)%w,(n2w(finish-begin));split.
- unfold descriptor;split;[rewrite Keep;[exact Pending|]|exact Length].
intro E;apply(f_equal w2n)in E;rewrite LengthAddress in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by lia;lia.
- rewrite frame_slot_offset,w2n_n2w,N.mod_small by lia;lia.
Qed.

Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.

Import Qz1 Qz50 Qz78b Qz41 Qz78c Qz78e Qze7.

Definition write_previous_length i finish:prog 64:=
Store(prior_length_address(strlit i))(Op asm.Sub[loc finish;loc "prev"]).




Theorem completing_ssz_descriptor {F}(s t:state 64 F) i_key finish_key arr i data previous limit lo hi:
0<i ->w2n arr+16*i<=dimword 64 ->hi<dimword 64 ->
lo<=w2n data ->w2n previous<=w2n limit ->w2n data+w2n limit<=hi ->
has_word s(strlit "arr")arr ->has_word s(strlit i_key)(n2w i) ->
has_word s(strlit finish_key)limit ->has_word s(strlit "prev")previous ->
bounded_witness_rows s arr(i-1)lo hi ->
memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w ->
evaluate(write_previous_length i_key finish_key,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
forall a,a<>(slice_address arr(n2w(i-1))+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Positive Fit Limit L Sorted R A I Fin Prev Rows Pending Run.
assert(Addr:eval s(prior_length_address(strlit i_key))=
Some(ValWord(slice_address arr(n2w(i-1))+n2w 8)%w)).
{ rewrite(prior_length_eval s _ _ _ A I),(proj2(descriptor_offset arr(i-1)8)).
assert(Shift:i*16=(i-1)*16+16)by lia.
rewrite Shift,<-!word_add_n2w.
f_equal;f_equal;stack_removeProof.wring. }
assert(Val:eval s(Op asm.Sub[loc finish_key;loc "prev"])=
Some(ValWord(n2w(w2n limit-w2n previous)))).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite Fin,Prev.
change(Some(ValWord(limit-previous)%w)=Some(ValWord(n2w(w2n limit-w2n previous)))).
rewrite <-(n2w_w2n(limit-previous)%w)at 1;rewrite word_sub_w2n by(apply WORD_LS;exact Sorted);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Written & Keep).
split;[|exact Keep].
assert(Width:w2n arr+16*(i-1+1)<=dimword 64)by lia.
pose proof(ssz_close_witness_row s t arr data (i-1)(w2n previous)(w2n limit)lo hi
Width Limit L Sorted R Rows ltac:(rewrite n2w_w2n;exact Pending) Written Keep)as After.
replace(i-1+1)with i in After by lia;exact After.
Qed.

Theorem ssz_pointer_store {F}(s t:state 64 F) arr i data offset lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "o")offset ->
bounded_witness_rows s arr i lo hi ->
evaluate(put_split_pointer,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
memory t(slice_address arr(n2w i))=panSem.Word(data+offset)%w.
Proof.
intros Fit A I P Off Rows Run.
assert(Addr:eval s(indexed_address(strlit "arr")(strlit "i")16)=
Some(ValWord(slice_address arr(n2w i))))by exact(indexed_eval _ _ _ _ _ _ A I).
assert(Val:eval s(Op asm.Add[loc "p";loc "o"])=Some(ValWord(data+offset)%w)).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite P,Off.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some(ValWord(data+offset)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Ptr & Keep).
exact(conj(ssz_pointer_store_keeps_rows s t arr i lo hi Fit Rows Keep)Ptr).
Qed.
End Qzbd4.

Module Qzbd5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qz78c Qz78d Qz796 Qzbd4 Qzbd3 Qz69 Qz5 Qz3 Qz1 Qz40 Qz150 Qz1c Qz50 Qz64 Qz47 Qz4a Qz51 Qz544 Qze7 Qz7 Qz9e Qz26.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition ssz_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Lower(loc "o")(loc "first");Cmp asm.Lower(loc "len")(loc "o");
Cmp asm.Lower(loc "o")(loc "prev")]).

Local Lemma checked_ssz_row_offsets {F}(s t:state 64 F) first last next len:
code s=guest_table ->has_word s(strlit "first")first ->
has_word s(strlit "prev")last ->has_word s(strlit "o")next ->has_word s(strlit "len")len ->
evaluate(split_guard,s)=(None,t) ->
t=s /\w2n first<=w2n next /\w2n next<=w2n len /\w2n last<=w2n next.
Proof.
intros C Fst Prev Next Len Run.
change(evaluate(If ssz_offset_test(discard "ssz_fail"[Const(n2w 23)])panLang.Skip,s)=(None,t))in Run.
pose proof(normal_ssz_failure_guard s t _ _ C Run)as Guard.
rewrite(if_zero _ _ _ _ Guard),evaluate_eqn in Run;injection Run as <-.
split;[reflexivity|].
unfold ssz_offset_test,loc in Guard;cbn[eval extra.OPT_MMAP]in Guard;rewrite Fst,Prev,Next,Len in Guard.
cbn[ValWord asm.word_cmp]in Guard;rewrite !word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n next)(w2n first)),(N.ltb_spec(w2n len)(w2n next)),
(N.ltb_spec(w2n next)(w2n last));try discriminate Guard;lia.
Qed.

Local Lemma ssz_previous_test {F}(s:state 64 F) i:
i<1073741824 ->has_word s(strlit "i")(n2w i) ->
eval s(Cmp asm.Less(Const(n2w 0))(loc "i"))=Some(ValWord(if 0<?i then n2w 1 else n2w 0)).
Proof.
intros Small I;cbn[loc eval];rewrite I;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs.
unfold Zs;change(INT_MIN 64)with 9223372036854775808.
rewrite word_0_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|].
change((9223372036854775808<=?0)%N)with false.
assert(Same:((Z.of_N 0<?Z.of_N i)%Z)=(0<?i)%N).
{ destruct(Z.ltb_spec(Z.of_N 0)(Z.of_N i)),(N.ltb_spec 0 i);try lia;reflexivity. }
change (Some(ValWord(if (Z.of_N 0 <? Z.of_N i)%Z then (n2w 1:word 64) else n2w 0)) =
Some(ValWord(if (0 <? i)%N then (n2w 1:word 64) else n2w 0))).
rewrite Same;reflexivity.
Qed.

Definition partial_witness_rows {F}(s:state 64 F) arr data i previous lo hi:Prop:=
bounded_witness_rows s arr(i-1)lo hi /\
(i=0 \/memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w).

Theorem checked_ssz_row_iteration {F}(s t:state 64 F) arr data len first j previous lo hi:
code s=guest_table ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "i")(n2w j) ->
has_word s(strlit "prev")previous ->partial_witness_rows s arr data j previous lo hi ->
evaluate(split_row,s)=(None,t) ->
exists next,has_word t(strlit "i")(n2w(j+1)) /\has_word t(strlit "prev")next /\
w2n next<=w2n len /\partial_witness_rows t arr data (j+1)next lo hi.
Proof.
intros C Small Fit L R Limit A P Len First I Prev [Rows Pending] Run.
pose proof Run as Whole.
rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & final & Value & Body & ->).
destruct(op_returns_word _ _ _ _ Value)as(next & ->).
set(entry:=set_var(strlit "o")(ValWord next)s)in *.
assert(LoadLocal:forall k w,k<>strlit "o" ->has_word s k w ->has_word entry k w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Ae:has_word entry(strlit "arr")arr)by(apply LoadLocal;[discriminate|exact A]).
assert(Pe:has_word entry(strlit "p")data)by(apply LoadLocal;[discriminate|exact P]).
assert(Ie:has_word entry(strlit "i")(n2w j))by(apply LoadLocal;[discriminate|exact I]).
assert(Oe:has_word entry(strlit "o")next)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(checked & Check & Tail).
destruct(checked_ssz_row_offsets entry checked first previous next len C
(LoadLocal (strlit "first") first ltac:(discriminate) First)
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev)Oe
(LoadLocal (strlit "len") len ltac:(discriminate) Len)Check)as(-> & Starts & Bounds & Increasing).
destruct(seq_done _ _ _ _ Tail)as(mid & Maybe & Rest).
assert(BeforePointer:bounded_witness_rows mid arr j lo hi /\locals mid=locals entry).
{ unfold if_previous in Maybe;rewrite(evaluate_eqn(If _ _ _))in Maybe;cbn[evaluate_body]in Maybe.
rewrite(ssz_previous_test _ _ Small Ie)in Maybe.
destruct(N.ltb_spec 0 j)as[Pos|Zero]in Maybe.
- change(evaluate(previous_length_store,entry)=(None,mid))in Maybe.
split.
+ apply(proj1(completing_ssz_descriptor entry mid "i" "o" arr j data previous next lo hi
Pos ltac:(lia) Limit L Increasing ltac:(lia) Ae Ie Oe
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev) Rows ltac:(destruct Pending;[lia|assumption]) Maybe)).
+ exact(proj1(store_keeps_bindings _ _ _ _ Maybe)).
- change(evaluate(panLang.Skip,entry)=(None,mid))in Maybe;rewrite evaluate_eqn in Maybe.
injection Maybe as <-;split;[intros i Earlier;lia|reflexivity]. }
destruct BeforePointer as(PreviousRows & Loc).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
assert(Fixed:forall k w,has_word entry k w ->has_word mid k w)
by(intros k w W;unfold has_word;rewrite Loc;exact W).
destruct(ssz_pointer_store mid u arr j data next lo hi Fit (Fixed _ _ Ae)
(Fixed _ _ Ie)(Fixed _ _ Pe)(Fixed _ _ Oe)PreviousRows Put)as(Completed & Pointer).
destruct(seq_done _ _ _ _ Advance)as(moved & MovePrev & Bump).
destruct(assignment_state _ _ _ _ MovePrev)as(o & Read & ->).
cbn[loc eval]in Read;rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),Loc,Oe in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Bump)as(idx & _ & ->).
exists next;split.
- pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl s _ I)as Step.
rewrite Whole,word_add_n2w in Step;exact Step.
- split.
+ apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]].
+ split;[exact Bounds|split;rewrite N.add_sub;[exact Completed|right;exact Pointer]].
Qed.
End Qzbd5.

Module Qzbd6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz78c Qz78d Qz78e Qzbd4 Qzbd5 Qzbd3 Qz69 Qz5 Qz3 Qz1 Qz150 Qz1c Qz50 Qz51 Qz8c Qz4d Qz8f Qz5f3 Qz42 Qze7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma split_keeps_witness_inputs k:
List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
Qz42.framed k split_row=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.

Theorem checked_ssz_rows_loop {F}(s t:state 64 F) arr data len first n i prev lo hi:
code s=guest_table ->n<1073741824 ->i<=n ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "prev")prev ->w2n prev<=w2n len ->
partial_witness_rows s arr data i prev lo hi ->
evaluate(While split_loop_test split_row,s)=(None,t) ->
exists last,has_word t(strlit "prev")last /\w2n last<=w2n len /\partial_witness_rows t arr data n last lo hi.
Proof.
intros C Small Le Fits L R Limit A P Len First Count I Prev PrevLen Rows Run.
revert C i Le A P Len First Count I prev Prev PrevLen Rows Run.
remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Code i Le Arr Data Len First Count I prev Prev PrevLen Rows Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(split_guard_value s i n I Count Le Small)in Run.
destruct(N.ltb_spec i n)as[More|Done]in Run.
2:{ injection Run as <-;assert(Same:i=n)by lia;subst i;exists prev;auto. }
cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb] in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[ret|]u]eqn:E in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ E)as Flow.
destruct ret;try exact(ltac:(contradiction)).
all:discriminate Run. }
destruct(checked_ssz_row_iteration (dec_clock s)u arr data len first i prev lo hi Code
ltac:(lia)ltac:(lia) L R Limit Arr Data Len First I Prev Rows E)as(next & Ix & Previous & NextLen & Filled).
assert(Keep:forall k w,List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
has_word s k w ->has_word u k w).
{ intros k w Member Old;unfold has_word;rewrite(Qz42.framed_sound k split_row
(split_keeps_witness_inputs k Member)(dec_clock s)u None E Logic.I);exact Old. }
pose proof(panSem.evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
refine(IH (clock u)ltac:(lia)u eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ E)Code)
(i+1) _ _ _ _ _ _ Ix next Previous NextLen Filled Run).
- lia.
- exact(Keep (strlit "arr") arr ltac:(cbn;auto) Arr).
- exact(Keep (strlit "p") data ltac:(cbn;auto) Data).
- exact(Keep (strlit "len") len ltac:(cbn;auto) Len).
- exact(Keep (strlit "first") first ltac:(cbn;auto) First).
- exact(Keep (strlit "count") (n2w n) ltac:(cbn;auto 8) Count).
Qed.

Theorem returning_ssz_allocated_witness_rows {F}(s t:state 64 F) arr data len first n lo hi ret:
code s=guest_table ->0<n<1073741824 ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\bounded_witness_rows t arr n lo hi.
Proof.
intros C CountFit Fits L R Limit Range A P Len Fst Count Run.
rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & Body & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(value & z & V & Tail & ->).
assert(F0:has_word init(strlit "first")first)by(apply bind_other;[discriminate|exact Fst]).
cbn[loc eval]in V;rewrite F0 in V;injection V as <-.
set(entry:=set_var(strlit "prev")(ValWord first)init)in *.
destruct(Qz8f.seq_return_after (While split_loop_test split_row) _ _ _ _
(fun st fin r E=>byte_flow_sound (While split_loop_test split_row)eq_refl st fin(Some(panSem.Return r))E)
Tail)as(loop_end & Loop & Finish).
assert(Fixed:forall k w,k<>strlit "i" ->k<>strlit "prev" ->has_word s k w ->has_word entry k w).
{ intros k w I Prev W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
assert(Ae:has_word entry(strlit "arr")arr)by(apply Fixed;[discriminate|discriminate|exact A]).
assert(Le:has_word entry(strlit "len")len)by(apply Fixed;[discriminate|discriminate|exact Len]).
assert(Ce:has_word entry(strlit "count")(n2w n))by(apply Fixed;[discriminate|discriminate|exact Count]).
destruct(checked_ssz_rows_loop entry loop_end arr data len first n 0 first lo hi C
(proj2 CountFit)ltac:(lia)Fits L R Limit Ae
ltac:(apply Fixed;[discriminate|discriminate|exact P])Le
ltac:(apply Fixed;[discriminate|discriminate|exact Fst])Ce
ltac:(apply bind_other;[discriminate|apply bind_same])ltac:(apply bind_same) Range
ltac:(split;[intros j J;lia|auto])Loop)as(last_offset & Saved & Below & [Rows Pending]).
assert(AtEnd:forall key w, Qz42.framed key (While split_loop_test split_row)=true ->
has_word entry key w ->has_word loop_end key w).
{ intros key w Checked Old;unfold has_word;rewrite(Qz42.framed_sound key (While split_loop_test split_row)
Checked entry loop_end None Loop Logic.I);exact Old. }
assert(Az:has_word loop_end(strlit "arr")arr)by exact(AtEnd (strlit "arr") arr eq_refl Ae).
assert(Nz:has_word loop_end(strlit "count")(n2w n))by exact(AtEnd (strlit "count") (n2w n) eq_refl Ce).
destruct(return_after_store _ _ _ _ _ _ Finish)as(closed & Store & Exit).
destruct(completing_ssz_descriptor loop_end closed "count" "len" arr n data last_offset len lo hi
(proj1 CountFit)Fits Limit L Below R Az Nz (AtEnd (strlit "len") len eq_refl Le)Saved Rows
ltac:(destruct Pending;[lia|assumption])Store)as(AllRows & _).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & _).
unfold split_result in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body eval extra.OPT_MMAP loc]in Exit.
rewrite Loc,Az,Nz in Exit;cbn [option.OPTION_BIND] in Exit.
destruct(_<=?_)in Exit;[injection Exit as <- <-|discriminate Exit].
exact(conj eq_refl AllRows).
Qed.
End Qzbd6.

Module Qzbd7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import Ast.
Import panSem panProps.
Import Qz78a Qz878 Qz78c Qz796 Qz78e Qzbd6 Qz78b Qz18 Qzbd3 Qz69 Qz5 Qz3 Qz1 Qz67 Qz150 Qz544 Qz1c6 Qz9a Qze7 Qz7 Qz159 Qz4f Qz4d.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma return_after_ssz_check {F}(s t:state 64 F) g error next ret:
code s=guest_table ->
evaluate(Seq(If g(discard "ssz_fail"[Const error])panLang.Skip)next,s)=
(Some(panSem.Return ret),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(next,s)=(Some(panSem.Return ret),t).
Proof.
intros C Run.
destruct(returning_sequence (If g(discard "ssz_fail"[Const error])panLang.Skip)next s t ret eq_refl Run)
as(u & Guard & Rest).
pose proof(normal_ssz_failure_guard s u g error C Guard)as No.
rewrite(if_zero _ _ _ _ No),evaluate_eqn in Guard;injection Guard as <-.
exact(conj No Rest).
Qed.

Local Definition first_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Equal(loc "first")(Const(n2w 0));
Cmp asm.NotEqual(Op asm.And[loc "first";Const(n2w 3)])(Const(n2w 0));
Cmp asm.Lower(loc "len")(loc "first")]).

Lemma checked_first_witness_offset {F}(s:state 64 F) first len:
has_word s(strlit "first")first ->has_word s(strlit "len")len ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->
4<=w2n first /\w2n first<=w2n len.
Proof.
intros First Len Check.
unfold first_offset_test,loc in Check;cbn[eval extra.OPT_MMAP]in Check;rewrite First,Len in Check.
cbn[ValWord asm.word_cmp]in Check;rewrite word_lo_w2n in Check.
assert(MaskWord:(first && (n2w 3 && word_1comp(n2w 0)))%w=(first && n2w 3)%w).
{ apply(f_equal(fun x=>word_and first x));vm_compute;reflexivity. }
change(Some(ValWord(if negb(bool_decide((n2w 0:word 64)=
((if bool_decide(first=n2w 0)then n2w 1 else n2w 0) ||
((if negb(bool_decide((first && (n2w 3 && word_1comp(n2w 0)))%w=(n2w 0:word 64)))then n2w 1 else n2w 0) ||
((if w2n len<?w2n first then n2w 1 else n2w 0) || n2w 0)))%w))
then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Check.
rewrite MaskWord in Check.
destruct(bool_decide(first=n2w 0))eqn:Zero,
(bool_decide((first && n2w 3)%w=(n2w 0:word 64)))eqn:Aligned,
(N.ltb_spec(w2n len)(w2n first))as[Large|Fit];try discriminate Check.
assert(Nonzero:first<>n2w 0).
{ intro H;pose proof(proj2(bool_decide_spec _) H)as Eq;congruence. }
apply bool_decide_spec in Aligned.
assert(A:aligned 2 first).
{ apply aligned_bitwise_and;change((first && n2w 3)%w=n2w 0);exact Aligned. }
apply aligned_iff in A;change(w2n first mod 4=0)in A.
split;[|exact Fit].
destruct(N.lt_ge_cases(w2n first)4)as[H|H];[|exact H].
rewrite N.mod_small in A by exact H.
exfalso;apply Nonzero;exact(proj1(w2n_11 first(n2w 0)) A).
Qed.

Local Lemma witness_split_allocation {F}(s t:state 64 F) data len first n lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
0<n<1073741824 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
w2n first<=w2n len ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w n)] /\
bounded_witness_rows t base n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base CountFit L R Limit FirstBound P Len First Count Run.
pose proof(split_allocation_prefix s t ret base n M Hp Base Count (proj2 CountFit) Run)as Keep.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M)
eq_refl Call)as(arr & H & Fit & Frontier & -> & Mem & G)end.
change(heap_ptr_at s arr) in H;unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
assert(Extent:w2n base+16*n<=dimword 64).
{ specialize(Fit(proj2 Base)).
change(w2n base+w2n((n2w n:word 64)*n2w 16)%w<=
w2n(heap_next base((n2w n:word 64)*n2w 16)%w))in Fit.
assert(Bytes:w2n((n2w n:word 64)*n2w 16)%w=16*n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Bytes in Fit.
pose proof(w2n_lt(heap_next base((n2w n:word 64)*n2w 16)%w));lia. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st) in Rest end.
assert(Context:forall key w,key<>strlit "arr" ->has_word s key w ->has_word entry key w).
{ intros key w Different W;apply bind_other;[congruence|exact W]. }
destruct(returning_ssz_allocated_witness_rows entry final base data len first n lo hi ret
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) CountFit Extent L R Limit FirstBound
(bind_same _ _ _)
(Context (strlit "p") data ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) Len)
(Context (strlit "first") first ltac:(discriminate) First)
(Context (strlit "count") (n2w n) ltac:(discriminate) Count) Rest)as(Result & Rows).
exact(conj Result(conj Rows Keep)).
Qed.

Theorem returning_witness_split {F}(s t:state 64 F) data len lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit P Len Run.
change(evaluate(Seq (If(Cmp asm.Equal(loc "len")(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0)]))panLang.Skip)nonempty_witness,s)=
(Some(panSem.Return ret),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn [evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body eval loc]in Run.
rewrite Len in Run;cbn [ValWord asm.word_cmp]in Run.
destruct(bool_decide(len=n2w 0))eqn:Empty in Run.
{ cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb]in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists(n2w 0),0;split;[reflexivity|split;[lia|split;[intros i Below;lia|intros a _;reflexivity]]]. }
cbn [ValWord negb]in Run.
change(bool_decide((n2w 0:word 64)=n2w 0))with true in Run;cbn [negb]in Run.
rewrite(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq(If(Cmp asm.Lower(loc "len")(Const(n2w 4)))
(discard "ssz_fail"[Const(n2w 20)])panLang.Skip)offset_binding,s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_ssz_check s t _ _ _ _ (proj1 M) Run)as(_ & Offset).
destruct(returned_decl (strlit "first") One offset_read offset_tail s t ret Offset)
as(raw & after_first & Raw & Body & ->).
destruct(installed_split_first F s raw Raw)as(first & -> & Width).
set(first_entry:=set_var(strlit "first")(ValWord first)s)in *.
change(evaluate(Seq(If first_offset_test(discard "ssz_fail"[Const(n2w 21)])panLang.Skip)
count_binding,first_entry)=(Some(panSem.Return ret),after_first))in Body.
destruct(return_after_ssz_check first_entry after_first _ _ _ _ (proj1 M) Body)as(Check & BindCount).
assert(LenFirst:has_word first_entry(strlit "len")len)by(apply bind_other;[discriminate|exact Len]).
destruct(checked_first_witness_offset first_entry first len (bind_same _ _ _) LenFirst Check)
as(FirstMin & FirstBound).
destruct(returned_decl (strlit "count") One count_read count_body first_entry after_first ret BindCount)
as(count & after_count & Read & Tail & ->).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list
panLang.body eval]in Read.
unfold first_entry in Read.
rewrite(bind_same s (strlit "first") first)in Read;injection Read as <-.
set(n:=w2n first/4)in *.
assert(CountFit:0<n<1073741824).
{ change(w2n first<4294967296) in Width;unfold n;lia. }
assert(CountWord:word_lsr first 2=n2w n).
{ apply w2n_11;rewrite w2n_lsr,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
change(evaluate(count_body,set_var(strlit "count")(ValWord(word_lsr first 2))first_entry)=
(Some(panSem.Return ret),after_count))in Tail.
rewrite CountWord in Tail.
set(entry:=set_var(strlit "count")(ValWord(n2w n))first_entry)in *.
change(evaluate(Seq(If(Cmp asm.Lower(loc "lim")(loc "count"))
(discard "ssz_fail"[Const(n2w 22)])panLang.Skip)split_array_site,entry)=
(Some(panSem.Return ret),after_count))in Tail.
destruct(return_after_ssz_check entry after_count _ _ _ _ (proj1 M) Tail)as(_ & Alloc).
assert(Context:forall key w,key<>strlit "count" ->key<>strlit "first" ->
has_word s key w ->has_word entry key w).
{ intros key w Count First W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
destruct(witness_split_allocation entry after_count data len first n lo hi base ret
M Hp Base CountFit L R Limit FirstBound
(Context (strlit "p") data ltac:(discriminate) ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) ltac:(discriminate) Len)
ltac:(apply bind_other;[discriminate|apply bind_same]) (bind_same _ _ _) Alloc)
as(Result & Rows & Keep).
exists base,n;exact(conj Result(conj (proj2 CountFit)(conj Rows Keep))).
Qed.
End Qzbd7.

Module Qzbd8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbd7 Qz879 Qzbd3 Qz159 Qz78b Qz878 Qz18 Qz5 Qz3 Qz1 Qz150 Qz67 Qz83f Qz4f5 Qz55 Qz78c Qz4f Qze7 Qz83e Qz83c Qz3ab Qz69.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_witness_bytes_list {F}(s t:state 64 F) data len lim lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n len<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->has_word s(strlit "lim")lim ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\(0<n ->arr=base) /\
allocated_through(w2n arr+16*n)(globals t) /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit Width P Len Lim Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One])(strlit "ssz_split_var_list")
[loc "p";loc "len";loc "lim"]bytes_validation,s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite P,Len,Lim in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Pe:has_word entry(strlit "p")data)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Le:has_word entry(strlit "len")len)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returning_witness_split entry u data len lo hi base val M Hp Base L R Limit Pe Le Call)
as(arr & n & Result & Count & Rows & Keep).
lazymatch type of Rest with evaluate(_,?st)=_=>set(tail_entry:=st) in Rest end.
assert(Val:FLOOKUP(locals tail_entry)(strlit "r")=Some val)
by(unfold tail_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(bytes_validation_returns_split tail_entry final val ret Val Rest)as ->.
destruct(installed_split_lengths entry u base data len val M Hp (proj2 Base) Pe Le Width Call)
as(a & cnt & Answer & CntFit & _ & Origin & Allocated).
unfold split_answer in Answer;rewrite Result in Answer.
injection Answer as PtrEq CountEq;subst a.
rewrite !N.mod_small in CountEq by(change(dimword 64)with 18446744073709551616;lia).
subst cnt.
assert(C:code tail_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3)
bytes_validation eq_refl tail_entry final _ C Rest)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory u)in Mem.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
exists arr,n;split;[exact Result|split;[exact Count|split]].
- change(bounded_witness_rows final arr n lo hi);intros i Below.
destruct(Rows i Below)as(q & sz & Ptr & Size & Bounds).
exists q,sz;unfold descriptor;rewrite Mem;exact(conj Ptr(conj Size Bounds)).
- split;[exact Origin|split].
+ change(allocated_through(w2n arr+16*n)(globals final));rewrite Global;exact Allocated.
+ intros a Before;change(memory final a=memory s a);rewrite Mem;exact(Keep a Before).
Qed.
End Qzbd8.

Module Qzbd9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbc9 Qzbc8 Qzbd8 Qzbd3 Qz7b1 Qz7aa Qz7ab Qz7a6 Qz7a7 Qz2b5 Qz3ab Qz18 Qz1e Qz81 Qz159 Qz2ac Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz8c Qz50 Qz51 Qz64 Qz69 Qz4f Qz78c Qz334 Qz76.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_later_fields:=match witness_storage_binding with
|DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.

Local Definition witness_pair_store off index:prog 64:=
panLang.Store(increment(strlit "si")(n2w off))(RField index(loc "st0")).

Local Definition witness_storage_puts:prog 64:=
Seq(witness_pair_store 40 0)(Seq(witness_pair_store 48 1)witness_later_fields).

Local Definition witness_db_pointer:=Op Add[loc "wp";loc "w0"].
Local Definition witness_db_size:=Op Sub[loc "w1";loc "w0"].

Local Lemma witness_storage_shape:witness_storage_binding=
DecCall(strlit "st0")(Comb[One;One])(strlit "decode_bytes_list")
[witness_db_pointer;witness_db_size;Const(n2w 9223372036854775807);Const(n2w 1024)]
witness_storage_puts.
Proof. reflexivity. Qed.

Local Lemma witness_later_frame:input_tail_frame 56 [] witness_later_fields.
Proof. verify_input_tail. Qed.

Local Lemma storage_bytes_lookup (data len:word 64) pc ls rt:
lookup_code guest_table(strlit "decode_bytes_list")
[ValWord data;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_decode_bytes_list /\
ls=(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)
|+ (strlit "lim",ValWord(n2w 9223372036854775807)) |+ (strlit "maxb",ValWord(n2w 1024))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some
([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],
(function_body guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate].
Qed.

Local Lemma written_storage_fields {F}(s t:state 64 F) si arr n:
w2n si+96<dimword 64 ->has_word s(strlit "si")si ->
FLOOKUP(locals s)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]) ->
evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),s)=(None,t) ->
memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\
locals t=locals s /\globals t=globals s /\
(forall a,a<>(si+n2w 40)%w ->a<>(si+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Fit Si Pair Run;destruct(seq_done _ _ _ _ Run)as(u & Put40 & Put48).
destruct(store_keeps_bindings _ _ _ _ Put40)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Put48)as(L' & G').
assert(V40:eval s(RField 0(loc "st0"))=Some(ValWord arr))
by(cbn [eval loc];rewrite Pair;reflexivity).
assert(V48:eval u(RField 1(loc "st0"))=Some(ValWord(n2w n)))
by(cbn [eval loc];rewrite L,Pair;reflexivity).
assert(Siu:has_word u(strlit "si")si)by(unfold has_word;rewrite L;exact Si).
destruct(stored_word s u _ _ _ _ (increment_eval _ _ _ _ Si)V40 Put40)as(_ & A & Frame1).
destruct(stored_word u t _ _ _ _ (increment_eval _ _ _ _ Siu)V48 Put48)as(_ & B & Frame2).
split.
{ rewrite Frame2;[exact A|].
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[exact B|split;[congruence|split;[congruence|]]].
intros a N1 N2;rewrite Frame2,Frame1 by assumption;reflexivity.
Qed.

Theorem returned_witness_database_fields {F}(start s t:state 64 F) (wp wlen w1 si hp scratch:word 64) lo hi ret:
mapped start ->reached Qz1e.entry_call start witness_storage_binding s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n wp ->w2n wp+w2n wlen<=hi ->hi<=2^32 ->12<=w2n w1<=w2n wlen ->
has_word s(strlit "wp")wp ->has_word s(strlit "w0")(n2w 12) ->has_word s(strlit "w1")w1 ->
has_word s(strlit "si")si ->
evaluate(witness_storage_binding,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Order Wp W0 W1 Si Run.
rewrite witness_storage_shape in At,Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Call & _ & StoresAt & Stores & ->).
set(p:=(wp+n2w 12)%w);set(len:=(w1-n2w 12)%w).
cbn [extra.OPT_MMAP witness_db_pointer witness_db_size loc eval]in Args;rewrite Wp,W0,W1 in Args.
change(Some[ValWord(wp+(n2w 12+n2w 0))%w;ValWord len;
ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some args)in Args.
rewrite(proj1 WORD_ADD_0)in Args;change(wp+n2w 12)%w with p in Args;injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite(proj1 Ms)in Look.
destruct(storage_bytes_lookup _ _ _ _ _ Look)as[-> ->].
assert(Limit64:hi<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Limit;lia).
destruct(witness_subrange wp wlen (n2w 12) w1 lo hi L R Limit64 (proj1 Order)(proj2 Order))as(Plo & Phi).
change(lo<=w2n p)in Plo;change(w2n p+w2n len<=hi)in Phi.
assert(LenFit:w2n len<=2^32)by(pose proof(N.le_0_l(w2n p));lia).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(returning_witness_bytes_list entry u p len (n2w 9223372036854775807) lo hi hp val
Ms Hp ltac:(lia) Plo Phi Limit64 LenFit ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Call)
as(arr & n & -> & Count & Rows & Origin & Allocated & _).
assert(HPu:allocated_through(w2n hp)(globals u)).
{ exact(Qz7a7.decoder_heap_sound (w2n hp)(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look (dec_clock s)u _ Ms ltac:(exists hp;split;[exact Hp|lia]) Call). }
pose proof(preserves_key_sound(strlit "ssz_offs")6(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look entry u _ (proj1 Ms) Call)as Scu.
lazymatch type of Stores with evaluate(_,?st)=_=>set(put_entry:=st) in * end.
assert(Sie:has_word put_entry(strlit "si")si)by(apply bind_other;[discriminate|exact Si]).
assert(Pair:FLOOKUP(locals put_entry)(strlit "st0")=
Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))
by(unfold put_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold witness_storage_puts in Stores,StoresAt.
destruct(return_after_store _ _ _ _ _ _ Stores)as(half & S40 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(done & S48 & Tail).
assert(Both:evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),put_entry)=(None,done))
by(unfold witness_pair_store;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,S40;exact S48).
destruct(written_storage_fields put_entry done si arr n ltac:(pose proof(w2n_lt hp);lia) Sie Pair Both)as(A & B & Loc & G & Keep).
assert(Done:reached Qz1e.entry_call start witness_later_fields done).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ S48)].
eapply reached_child;[exact StoresAt|exact(seq_right_run _ _ _ _ S40)]. }
assert(Frame:forall a,w2n scratch+40<=w2n a ->
(w2n a<w2n si+56 \/w2n si+96<=w2n a) ->
allocated_through(w2n a+8)(globals u) ->memory final a=memory done a).
{ intros a Low Sep H.
apply(witness_later_frame F start done final si a scratch ret M Done);[|pose proof(w2n_lt hp);lia|exact Low|exact Sep|exact Tail].
split;[unfold has_word;rewrite Loc;exact Sie|split;[intros k sh Bad;discriminate Bad|]].
rewrite G;split;[exact(eq_trans Scu Sc)|exact H]. }
assert(Fields:forall off,40<=off<=48 ->memory final(si+n2w off)%w=memory done(si+n2w off)%w).
{ intros off Bound;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
- lia.
- left;lia.
- destruct HPu as(h & H & Range);exists h;split;[exact H|lia]. }
exists arr,n;split;[exact Count|split].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Fields by lia;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Fields by lia;exact B.
+ split;[|split;[exact Origin|]].
2:{ change(allocated_through(w2n arr+16*n)(globals final)).
exact(credit_check_sound _ (unrelated_heap_floor(w2n arr+16*n)) _
(Qz7a7.decoder_heap_sound(w2n arr+16*n)) witness_later_fields
ltac:(vm_compute;reflexivity) done final _ (path_mapped _ _ _ _ M Done)
ltac:(rewrite G;exact Allocated) Tail Logic.I). }
change(bounded_witness_rows final arr n lo hi).
intros i Below;destruct(Rows i Below)as(q & sz & (Cell & Size) & Lower & Upper).
specialize(Origin ltac:(lia));subst arr.
destruct Allocated as(frontier & HFront & Range).
assert(CellFrame:forall k,k+8<=16 ->
memory final(hp+n2w(i*16+k))%w=memory u(hp+n2w(i*16+k))%w).
{ intros k K;rewrite Frame.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt frontier);pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- exists frontier;split;[exact HFront|rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia]. }
exists q,sz;split;[|auto].
unfold descriptor;rewrite(proj2(descriptor_offset hp i 8)),(proj1(descriptor_offset hp i 8)).
replace(i*16)with(i*16+0)at 1 by lia.
rewrite !CellFrame by lia.
rewrite N.add_0_r;rewrite(proj1(descriptor_offset hp i 8))in Cell.
rewrite(proj2(descriptor_offset hp i 8))in Size;exact(conj Cell Size).
Qed.
End Qzbd9.

Module Qzbda.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzbca Qzbd9 Qzbd3 Qz7b1 Qz159 Qz3ab Qz18 Qz1e Qz81 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qz2ac Qz4f Qz69.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem decoded_input_witness_rows {F}(start s t:state 64 F) data bytes offset si hp scratch lo hi ret:
mapped start ->reached Qz1e.entry_call start input_witness_fields s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
has_word s(strlit "o_wit")offset ->has_word s(strlit "si")si ->
evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Offset P Len Wit Rec Run.
assert(Fit:hi<dimword 64).
{ change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(returning_witness_storage_entry s t data bytes offset scratch hp lo hi ret
(proj1(path_mapped _ _ _ _ M At))Sc ltac:(lia)L R Fit Offset P Len Wit Run)
as(wp & wlen & w1 & w2 & entry & final & Wp & Wlen & W0 & W1 & W2 & O1 & O2 & O3 &
Lo & Hi & Keeps & G & C & Call & Mem & GEnd & Reaches).
assert(Si:has_word entry(strlit "si")si).
{ apply Keeps;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|exact Rec]. }
destruct(returned_witness_database_fields start entry final wp wlen w1 si hp scratch lo hi ret M
(Reaches _ _ At) ltac:(unfold heap_ptr_at;rewrite G;exact Hp)ScSi SiHp Heap
ltac:(rewrite G;exact Sc) Lo Hi Limit ltac:(lia) Wp W0 W1 Si Call)
as(arr & n & Count & A & B & Rows & Origin & Extent).
exists arr,n;rewrite <-Mem,<-GEnd;split;[exact Count|split;[exact A|split;[exact B|]]].
split;[unfold bounded_witness_rows,Qz69.descriptor in *;rewrite <-Mem;exact Rows|auto].
Qed.
End Qzbda.

Module Qzbdb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7c7 Qz980 Qz7a1 Qz7a0 Qz7b1 Qzbda Qzbd3 Qz69 Qz1e Qz7a2 Qz4a Qz2ac Qz159 Qze0 Qz320 Qz2e9 Qzfc Qz5 Qz3 Qz1 Qz150 Qz1c Qz50 Qze7 Qz18 Qz7a7 Qz334 Qz3ab Qz76 Qz2b5 Qz4f Qz67 Qz7ab Qz55 Qz81 Qz289 Qzd0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition input_record_tail:=match input_record_allocation with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Local Definition witness_begin(p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "wp")|_=>false end.

Local Definition witness_input_slots:=List.map strlit["p";"len";"o_wit";"si"].

Local Lemma allocated_witness_input_rows {F}(start s t:state 64 F)
(data bytes offset si scratch:word 64) lo hi ret:
mapped start ->reached Qz1e.entry_call start input_record_allocation s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->has_word s(strlit "o_wit")offset ->
evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi Heap Sc L R Limit Offset P Len Wit Run.
change(reached Qz1e.entry_call start
(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail)s)in At.
change(evaluate(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail,s)=
(Some(panSem.Return ret),t))in Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Alloc & _ & BodyAt & Body & ->).
injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold lookup_code in Look;rewrite(proj1 Ms),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 96) val
(proj1 Ms) eq_refl Alloc)as(ptr & H & Room & Top & -> & _ & G)end.
change(heap_ptr_at s ptr)in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Si:has_word entry(strlit "si")si)by apply bind_same.
assert(Initial:forall key w,key<>strlit "si" ->has_word s key w ->has_word entry key w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Site:prefix_target witness_begin witness_input_slots input_record_tail=Some input_witness_fields)
by reflexivity.
destruct(checked_prefix_path _ _ _ _ Site _ _ _ _ _ BodyAt Body)
as(witness_entry & witness_exit & Path & WitnessAt & Slots & Witness).
assert(Keep:forall k w,List.In k witness_input_slots ->has_word entry k w ->
has_word witness_entry k w)by(intros k w K W;unfold has_word;rewrite(Slots k K);exact W).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Cut & CutState).
pose proof(f_equal snd CutState)as CutGlobals.
assert(Floor:allocated_through(w2n si+96)(globals entry)).
{ exists(heap_next si(n2w 96));change(globals entry)with(globals u);rewrite G,FLOOKUP_UPDATE.
split;[reflexivity|exact(conj (Room Heap) Top)]. }
assert(Mentry:mapped entry)by exact(path_mapped _ _ _ _ M BodyAt).
assert(Extent:allocated_through(w2n si+96)(globals witness_entry)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
exact(credit_check_sound _ (unrelated_heap_floor(w2n si+96)) _
(Qz7a7.decoder_heap_sound(w2n si+96)) (before_mark witness_begin input_record_tail)
ltac:(vm_compute;reflexivity) entry cut _ Mentry Floor Cut Logic.I). }
assert(ScEnd:FLOOKUP(globals witness_entry)(strlit "ssz_offs")=Some(ValWord scratch)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound(strlit "ssz_offs")6)
(before_mark witness_begin input_record_tail)eq_refl entry cut _ (proj1 Mentry)Cut).
change(FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)).
rewrite G,FLOOKUP_UPDATE;exact Sc. }
destruct Extent as(base & Base & Bounds).
destruct(decoded_input_witness_rows start witness_entry witness_exit data bytes offset si base scratch lo hi ret
M WitnessAt Base ScSi (proj1 Bounds)(proj2 Bounds)ScEnd L R Limit Offset
(Keep (strlit "p") data ltac:(cbn;auto) (Initial (strlit "p") data ltac:(discriminate) P))
(Keep (strlit "len") bytes ltac:(cbn;auto) (Initial (strlit "len") bytes ltac:(discriminate) Len))
(Keep (strlit "o_wit") offset ltac:(cbn;auto 8) (Initial (strlit "o_wit") offset ltac:(discriminate) Wit))
(Keep (strlit "si") si ltac:(cbn;auto 8) Si) Witness)
as(arr & n & Count & A & B & Rows & Origin & Allocated).
assert(Answer:ret=ValWord si).
{ assert(Last:prefix_target return_mark [strlit "si"] input_record_tail=Some(panLang.Return(loc "si")))
by reflexivity.
destruct(checked_prefix _ _ _ _ Last _ _ _ _ _ BodyAt Body)as(last & r & _ & RSlots & Return).
apply returned_expression in Return;change(FLOOKUP(locals last)(strlit "si")=Some ret)in Return.
rewrite(RSlots _ (or_introl eq_refl)),Si in Return;congruence. }
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Witness)as(exit & Return & Data).
rewrite Body in Return;injection Return as <-.
pose proof(f_equal fst Data)as Mem;change(memory final=memory witness_exit)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals final=globals witness_exit)in Gl.
split;[exact Answer|exists arr,n;split;[exact Count|split]].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Mem;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Mem;exact B.
+ split.
* change(bounded_witness_rows final arr n lo hi);unfold bounded_witness_rows,descriptor in *.
rewrite Mem;exact Rows.
* split;[intros Positive;rewrite(Origin Positive);exact(proj1 Bounds)|].
change(allocated_through(w2n arr+16*n)(globals final));rewrite Gl;exact Allocated.
Qed.

Theorem decoded_stateless_witness_rows {F}(start s t:state 64 F)
(data bytes si scratch limit:word 64) lo ret:
mapped start ->reached Qz1e.entry_call start stateless_decoder_body s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=w2n limit ->w2n limit<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo(w2n limit) /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp Gap Heap Sc Lower Range Limit P Len Run.
destruct(outer_decoder_context start s t scratch data bytes si limit ret M At Sc Hp P Len Range Run)
as(mid & Mid & Tail & G & Ptr & Length & Fit).
destruct(outer_witness_allocation start mid t scratch (data+n2w 2)%w (bytes-n2w 2)%w si limit ret
M Mid ltac:(rewrite G;exact Sc)ltac:(unfold heap_ptr_at;rewrite G;exact Hp)
Ptr Length Gap Heap Fit Tail)
as(u & last & offset & U & Rest & E & GU & P' & _ & O & _ & L' & Upper).
assert(Base:lo<=w2n(data+n2w 2)%w).
{ rewrite frame_slot_offset;[lia|change(2^32)with 4294967296 in Limit;
change(dimword 64)with 18446744073709551616;lia]. }
destruct(allocated_witness_input_rows start u last (data+n2w 2)%w (bytes-n2w 2)%w
offset si scratch lo(w2n limit)ret M U ltac:(unfold heap_ptr_at;rewrite GU,G;exact Hp)
Gap Heap ltac:(rewrite GU,G;exact Sc) Base Fit Limit Upper P' L' O Rest)
as(Out & arr & n & Count & A & B & Rows & Older & Extent).
pose proof(f_equal fst E)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd E)as Gl;change(globals t=globals last)in Gl.
split;[exact Out|exists arr,n;rewrite Mem,Gl;split;[exact Count|split;[exact A|split;[exact B|]]]].
split;[unfold bounded_witness_rows,descriptor;rewrite Mem;exact Rows|auto].
Qed.
End Qzbdb.

Module Qzbdc.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz26 Qze Qz1 Qz1f3 Qz1f4 Qz1f2 Qz68 Qz1f0 Qz1f1.
Open Scope N_scope.

Import Qz1f5 Qz4a.
Theorem completed_copy_preserves_older_word input base len addr (s t:state 64 HostMemory) :
w2n addr+8<=w2n base -> w2n base+len+8<=dimword 64 -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros Below Limit Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) -> memory t addr=memory s addr)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;reflexivity. }
change (negb (bool_decide (n2w 1=(n2w 0:word 64)))) with true in Run.
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(copy_step,dec_clock s)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact (copy_step_no_break _ _ Step).
+ exfalso;pose proof (counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock s) _ I) as Post.
rewrite Step in Post;exact Post.
- assert (Room:inputStart+16+k+8<=inputEnd) by (change (1073741840+k+8<=1207959552);lia).
assert (Mapped:sh_memaddrs s (n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change ((1073741840+k) mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change (1073741824<=1073741840+k<1207959552) ||
change (1073741840+k<18446744073709551616);lia. }
destruct (input_copy_iteration input k base old (dec_clock s) mid I P W Oracle Host Mapped Room Step)
as (Written & Others & Valid & Host' & Loc).
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & Sh & _ & _ & _ & _ & _ & Oracle').
transitivity(memory mid addr);[|apply Others;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
eapply (IH (len+7-(k+8)) ltac:(lia) (k+8) eq_refl mid t
(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ exact Run.
Qed.
End Qzbdc.

Module Qzbdd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz1f6 Qz1ef Qz1f5 Qze Qz1f4 Qz1 Qz4d Qz8f Qzdf Qz73 Qz4f Qz3 Qz5 Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzbdc Qz1f7.
Lemma input_tail_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
has_word s(strlit "len")(n2w(LENGTH input)) ->has_word s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros Base Below Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei) as (w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(No:@return_spec HostMemory (fun _=>False) (While copy_guard copy_step)) by (apply while_return_spec;exact copy_step_no_return).
destruct(seq_return_after (While copy_guard copy_step) copy_ret entry tw ret No Ew) as (z & Loop & End).
assert(I:has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "w")(n2w 0) /\
has_word entry(strlit "len")(n2w(LENGTH input)) /\has_word entry(strlit "p")base).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as (I & W & L & P).
pose proof(completed_copy_fits entry z _ Domain L I Loop) as Fit.
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Fit;change(1073741840+guest_input_length input<=1207959552);lia).
assert(Length:has_word entry(strlit "len")(n2w(guest_input_length input))) by (unfold guest_input_length;rewrite n2w_w2n;exact L).
destruct(completed_copy_state input base _ entry z Al Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain ltac:(intros j _ J;lia) Loop) as (Pz & Lz & Copy).
assert(Limit:w2n base+guest_input_length input+8<=dimword 64)by(change(w2n base<=2952790016)in Base;change(1073741840+guest_input_length input<=1207959552)in Cap;change(w2n base+guest_input_length input+8<=18446744073709551616);lia).
pose proof(completed_copy_preserves_older_word input base _ addr entry z Below Limit Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain Loop)as Keep.
rewrite evaluate_eqn in End;cbn [evaluate_body copy_ret copy_tail blob function_body guestFn_input_blob body eval extra.OPT_MMAP] in End.
unfold guest_input_length in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn [option.OPTION_BIND Basics.compose] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
exact Keep.
Qed.
Theorem returned_blob_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Hp B Below Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
pose proof(alloc_return_ffi entry mid _ C Run) as Ffi.
destruct(evaluate_invariants _ _ _ _ Run) as (_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a) in * end.
change(memory last addr=memory s addr);transitivity(memory cont addr);[|change(memory mid addr=memory s addr);rewrite Mem;reflexivity].
refine(input_tail_preserves_older_word input base addr cont last ret B Below Align _ _ _ _ _ Tail).
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont) with (sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.
End Qzbdd.

Module Qzbde.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz44a Qz1c Qz42 Qze0 Qz40 Qz5f3.
Open Scope N_scope.
Local Opaque evaluate.
Section Stores.
Context {F:Type}.
Definition store_audit (p:prog 64)(P Q Safe:state 64 F->Prop):=
(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) /\
(forall s u a e,P s ->reached p s (Store a e) u ->Safe u).
Lemma audit_strengthen p (P Q S P' Q':state 64 F->Prop):
(forall s,P' s ->P s) ->(forall s,Q s ->Q' s) ->store_audit p P Q S ->store_audit p P' Q' S.
Proof. intros A B (Post & Obs);split;intros;eauto. Qed.
Lemma audit_seq a b P I Q S:store_audit a P I S ->store_audit b I Q S ->store_audit(Seq a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;destruct(seq_done _ _ _ _ E)as(u & First & End);eauto.
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Definition branch_pre (g:exp 64)(on:bool)(P:state 64 F->Prop)(s:state 64 F):=
P s /\exists w,eval s g=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=on.
Lemma audit_if g a b P Q S:store_audit a (branch_pre g true P)Q S ->
store_audit b (branch_pre g false P)Q S ->store_audit(If g a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
+ apply(A s t);[split;[exact H|exists w;auto]|exact E].
+ apply(B s t);[split;[exact H|exists w;auto]|exact E].
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;destruct(negb _)eqn:On in Tail.
+ eapply SA;[split;[exact H|eexists;split;eassumption]|exact Tail].
+ eapply SB;[split;[exact H|eexists;split;eassumption]|exact Tail].
Qed.
Lemma audit_while g b (P T Safe:state 64 F->Prop):
(forall s w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->T(dec_clock s)) ->
ordinary_with_bytes b=true ->store_audit b T P Safe ->store_audit(While g b)P P Safe.
Proof.
intros Enter Ordinary (Post & Obs).
assert(All:forall fuel(s:state 64 F),clock s=fuel ->P s ->
(forall t,evaluate(While g b,s)=(None,t) ->P t) /\(forall u a e,reached(While g b)s (Store a e)u ->Safe u)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- H;split.
- intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;exact H].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl].
assert(T0:T(dec_clock s))by(eapply Enter;[exact H|exact G|intro Eq;subst;discriminate On]).
destruct(evaluate(b,dec_clock s))as[[res|]v]eqn:Body;[pose proof(byte_flow_sound b Ordinary _ _ _ Body)as Fw;destruct res;try contradiction;discriminate E|].
apply(proj1(IH(clock v) ltac:(pose proof(evaluate_clock _ _ _ _ Body);cbn [clock dec_clock set_clock]in *;lia) v eq_refl (Post _ _ T0 Body)) t E).
- intros u a e R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ eapply Obs;[eapply Enter;eassumption|exact Tail].
+ match goal with D:_=None \/_=Some panSem.Continue|-_=>destruct D as[->| ->]end.
* match goal with B:evaluate(b,dec_clock s)=(None,?z)|-_=>eapply(proj2(IH(clock z) ltac:(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock]in *;lia) z eq_refl (Post _ _ (Enter _ _ H ltac:(eassumption) ltac:(eassumption)) B)));exact Tail end.
* match goal with B:evaluate(b,_)=_|-_=>exact(False_rect _ (byte_flow_sound b Ordinary _ _ _ B))end. }
split;intros;eapply(proj1(All _ _ eq_refl ltac:(eassumption))) || eapply(proj2(All _ _ eq_refl ltac:(eassumption)));eassumption.
Qed.
End Stores.
End Qzbde.

Module Qzbdf.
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
Import Qz1.
Open Scope N_scope.

Import Qz3f.
Import Qzbde Qz318 Qz5 Qz3 Qz81 Qz4f9 Qz42 Qz40 Qz44a.
Definition word_store_site(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition divider_read_callee(f:mlstring):=bool_decide(f=strlit "nlz32" \/f=strlit "div64by32").
Example divider_reads_closed:forallb(excluded_entry word_store_site divider_read_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Bind.
Context {F:Type}.
Lemma audit_no_store p (P Q S:state 64 F->Prop):excludes_site word_store_site divider_read_callee p=true ->
(forall s,P s ->code s=guest_table) ->(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) ->store_audit p P Q S.
Proof.
intros Ex C H;split;[exact H|intros s t a e Init R;pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (C s Init) Ex R);discriminate].
Qed.
Lemma audit_store a e(P Q S:state 64 F->Prop):
(forall s,P s ->S s) ->(forall s t,P s ->evaluate(Store a e,s)=(None,t) ->Q t) ->store_audit(Store a e)P Q S.
Proof.
intros Good Post;split;[exact Post|intros s t x y Init R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(b & u & Edge & _)];[apply Good;exact Init|inversion Edge]].
Qed.
Lemma audit_declaration key sh e b(P T U Q S:state 64 F->Prop):
(forall s v,P s ->eval s e=Some v ->T(set_var key v s)) ->store_audit b T U S ->
(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(Dec key sh e b)P Q S.
Proof.
intros Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & A & Run & ->);eauto.
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Lemma audit_binding key sh f args b(P T U Q S:state 64 F->Prop):divider_read_callee f=true ->
(forall s,P s ->code s=guest_table) ->
(forall s vs pc ls rt v z,P s ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->T(set_var key v(set_locals(locals s)z))) ->
store_audit b T U S ->(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(DecCall key sh f args b)P Q S.
Proof.
intros Leaf C Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Run & ->).
apply(Leave s u H);apply(Post _ _ (Enter _ _ _ _ _ _ _ H Look Call) Run).
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ match goal with A:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ (C s H) A Leaf)as Ex end.
pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (child_code _ _ _ _ (C s H) Edge) Ex Tail);discriminate.
+ match goal with A:Qz81.entry_call _ _ _ _ _ _|-_=>destruct A as(vs & _ & Look & _)end.
eapply Obs;[eapply Enter;eassumption|exact Tail].
Qed.
End Bind.
End Qzbdf.

Module Qzbe0.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz7c1 Qz44f Qz1 Qzab6 Qz8e6 Qz4a6 Qz3b7 Qz4a5.
Import Qz8c7.
Import Qz8d4 Qz8df.
Import Qz8bc.
Import Qz17b Qz4a Qz7bc Qz7bb Qz1fc Qz620 Qz3a0 Qzbdf Qz61f Qz8c.
Definition precheck_children f:=precheck_allowed f && negb(bool_decide(f=strlit "precheck_host_ssz_header")).
Definition scratch_slot (a:exp 64):option(word 64):=match a with
|Var Global k=>if bool_decide(k=strlit "ssz_offs") then Some(n2w 0) else None
|Op Add [Var Global k;Const n]=>if bool_decide(k=strlit "ssz_offs") then Some n else None
|_=>None end.
Lemma scratch_slot_eval {F}(u:state 64 F)a dst base off:scratch_slot a=Some off ->
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord base) ->eval u a=Some(ValWord dst) ->dst=(base+off)%w.
Proof.
intros K P A;unfold scratch_slot in K;
repeat first [discriminate K|match type of K with context[if bool_decide ?X then _ else _]=>destruct(bool_decide X) eqn:X0 in K;[apply bool_decide_spec in X0;subst|discriminate K] end|
match type of K with context[match ?x with _=>_ end]=>destruct x end];
injection K as <-;cbn[eval lookup_kvar extra.OPT_MMAP]in A;rewrite P in A;cbn[ValWord]in A;injection A as <-;try reflexivity;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition bad_scratch_store(p:prog 64):=match p with
|Store a _=>match scratch_slot a with Some n=>negb(existsb(fun off=>bool_decide(n=n2w off))[0;8;16;24])|None=>true end|StoreByte _ _=>true|_=>false end.
Example precheck_store_checks:
forallb(excluded_entry word_store_site precheck_children)(functions guestAst)=true /\
scalar_store_scope word_store_site precheck_children FEMPTY pre_tail=true /\
forallb(excluded_entry bad_scratch_store precheck_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma pre_tail_word_frame {F}(s t:state 64 F)scratch addr r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_tail,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct precheck_store_checks as(W & Typed & Safe).
refine(run_memory_cell pre_tail s addr C _ (pre_tail,s)(reached_root _ _) eq_refl r t Run).
split.
- intros a rhs u dst val At A V.
destruct(scoped_stores_scalar word_store_site precheck_children W pre_tail FEMPTY Typed s u a rhs C ltac:(intros k sh Bad;discriminate Bad) At eq_refl val V)as(w & ->).
pose proof(excluded_reach _ _ Safe pre_tail s (Store a rhs) u C eq_refl At)as Good.
cbn[bad_scratch_store]in Good;destruct(scratch_slot a)as[n|]eqn:Slot;[|discriminate];apply Bool.negb_false_iff in Good;apply existsb_exists in Good as(off & In & Same);apply bool_decide_spec in Same;subst n.
pose proof(proj2(reached_keeps_key _ _ (precheck_closed(strlit "ssz_offs")) pre_tail s _ u C eq_refl At))as G.
assert(P:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
assert(D:dst=(scratch+n2w off)%w).
{ exact(scratch_slot_eval u a dst scratch _ Slot P A). }
subst dst;cbn[flatten misses_words];split;[|exact I];intro Eq;apply(f_equal w2n)in Eq;assert(off<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia);rewrite frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a rhs u dst At;pose proof(excluded_reach _ _ Safe pre_tail s (StoreByte a rhs)u C eq_refl At);discriminate.
Qed.

Import Qz4d Qz1f8 Qz1f7 Qzd Qz54.
Theorem host_precheck_older_word {F}(s t:state 64 F)scratch addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & u & Args & L & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C precheck_lookup L)as ->.
rewrite pre_shape in Body;destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after _ _ entry fin ret (shared_read_no_return _ _ _) Main)as(after & Read & Tail).
pose proof(shared_read_memory _ _ _ _ _ _ _ Read)as Mem.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(blob_length_read,entry) C eq_refl _ _ Read)as G.
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C)).
assert(P:FLOOKUP(globals after)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
change(memory fin addr=memory s addr);transitivity(memory after addr);[|rewrite Mem;reflexivity].
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(pre_guard,after))as[o z]eqn:Guard.
pose proof(read_only_observation (@memory 64 F) (fun _=>false) ltac:(intros f Bad;discriminate Bad) pre_guard eq_refl _ _ _ Ca Guard)as Mz.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(pre_guard,after) Ca eq_refl _ _ Guard)as Gz.
change(memory z=memory after)in Mz;destruct o;[injection Tail as _ <-;now rewrite Mz|].
rewrite(pre_tail_word_frame z fin scratch addr _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard)Ca) (eq_trans Gz P) Low Tail),Mz;reflexivity.
Qed.
End Qzbe0.

Module Qzbe1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7e5 Qz7a7 Qz289.
Import Qzbdd Qzbe0 Qz7e7 Qz7bc Qz1fc.
Lemma returning_tail_memory {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
End Qzbe1.

Module Qzbe2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz694 Qz68e Qz683 Qz68b Qz678 Qz682 Qz5ae Qz5a4 Qz16b Qz189 Qz158 Qz184 Qz18 Qz4f Qz5 Qz3 Qz1 Qz150 Qz14e Qz54b Qz5b0 Qz159 Qz5ad Qz67.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition database_index_owned {F}(s:state 64 F) tab keys nodes order cap rows owns :=
node_database_index s tab keys nodes order cap rows /\
(rows=0 \/owned_terminal_table s tab(n2w 256)owns).

Lemma database_ready_fields {F}(s:state 64 F) tab keys nodes order cap pos next:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next.
Proof.
intros((Layout & Header) & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & N & _ & _).
split;[exact N|apply Header;auto].
Qed.

Lemma database_ready_terminals {F}(s:state 64 F) tab keys nodes order cap pos next owns:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
owned_terminal_table s tab(n2w 256)owns ->
allocated_terminals s nodes(n2w 256)next owns.
Proof.
intros Ready (got_nodes & got_next & N & V & Own).
destruct(database_ready_fields _ _ _ _ _ _ _ _ Ready)as(OldNodes & OldNext).
destruct N as[_ EqN];rewrite(proj2 OldNodes)in EqN;injection EqN as <-.
destruct V as[_ EqV];rewrite(proj2 OldNext)in EqV;injection EqV as <-.
exact Own.
Qed.

Theorem database_owned_values {F}(s:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
outer_values s tab owns.
Proof.
intros [EmptyOrReady Registered];destruct EmptyOrReady as[(_ & Empty & _)|(pos & next & Ready & Count & _)].
- left;exact Empty.
- right;destruct Registered as[->|Registered];[lia|].
exact(routed_terminal_values s tab keys nodes order 32 32 cap pos next owns Ready
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
Qed.

Theorem database_set_preserves_registered_values {F}(s t:state 64 F)
tab hp keys nodes order cap rows total key value ret owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->owns value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros [Index Registered] Row Cap Fit SeparatedRanges KeyFit Hp End Low Al Ao Arrays M T K V New Run.
destruct(node_database_insert s t tab keys nodes order cap rows total key (panSem.Word value) ret
Index Row Cap Fit SeparatedRanges KeyFit M T V K Run)as(After & Keep).
split;[split;[exact After|right]|exact Keep].
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Count & Frontier)].
- subst rows.
destruct After as[(Impossible & _)|(pos & next & Ready & P & Next)];[discriminate Impossible|].
destruct(database_ready_fields t tab keys nodes order cap pos next Ready)as(Nodes & Frontier).
exists nodes,next;split;[exact Nodes|split;[exact Frontier|]].
pose proof(empty_table_set_value s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap
(panSem.Word value)ret M T V Empty (proj2 Layout)
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)(proj1 Layout)Run)as Stored.
intros i v Bound _ Value.
assert(Id:i=n2w 1).
{ rewrite <-(n2w_w2n i);f_equal;lia. }
unfold node_link in Value;rewrite Id,Stored in Value;injection Value as <-;exact New.
- destruct Registered as[->|Registered];[lia|].
exact(setter_terminal_values s t tab hp keys nodes order pos 32 32 cap next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) Hp End Low Al Ao Arrays M T V K
(or_intror eq_refl) (database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)
New Run).
Qed.
End Qzbe2.

Module Qzbe3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzbe2 Qz694 Qz699 Qz69d Qz683 Qz68b Qz184 Qz5ae Qz14e Qz4a Qzd4 Qz5b0 Qz159 Qz54b Qz18 Qz4f Qz3 Qz1 Qz8f Qz5 Qz7 Qz34 Qz64c Qz3ab Qz334.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem database_owned_above_frame {F}(s t:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
2*rows<=cap ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap rows owns.
Proof.
intros [Index Registered] Count D B Keep.
split;[exact(database_index_below_write s t tab keys nodes order cap rows Index D B Keep)|].
destruct Index as[(Zero & _ & _)|(pos & next & Ready & P & Next)];[left;exact Zero|].
destruct Registered as[->|Registered];[lia|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Array & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite D;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell|].
rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane;apply Keep.
assert(G:w2n(nodes:word 64)+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(bounded_node_field nodes i (n2w(8*lane))cap G)by
(try lia;destruct Lane as[->| ->];vm_compute;reflexivity).
lia.
Qed.

Theorem registered_database_set_call {F}(s t:state 64 F) tab hp keys nodes order cap rows total
key value tab_expr key_expr val_expr owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->eval s tab_expr=Some(ValWord tab) ->
eval s key_expr=Some(ValWord key) ->eval s val_expr=Some(ValWord value) ->owns value ->
evaluate(discard "htab_set"[tab_expr;key_expr;val_expr],s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
(forall a,outside_table tab order cap a ->memory t a=memory s a).
Proof.
intros Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M T K V New Run.
destruct(ordinary_call_exit _ _ _ _ _ Run I)
as(args & body & ls & shape & ret & u & Args & Lookup & E & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),(proj1(proj2 database_declarations))in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(database_set_preserves_registered_values entry u tab hp keys nodes order cap rows total key value ret owns
Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M eq_refl eq_refl eq_refl New E)as(After & Keep).
split;[exact After|split;[|exact Keep]].
exact(setter_keeps_frontier (w2n order+(cap+1)*8) entry u _ M
(ex_intro _ hp(conj Hp(conj Arrays Limit))) E I).
Qed.

Import Qz69e Qz69a Qz41 Qz1c5 Qz17c Qz2b5 Qz64 Qz1c Qz69.

Definition database_row_address arr count (addr:word 64):Prop :=
exists i,i<count /\addr=slice_address arr(n2w i).

Theorem registered_database_iteration {F}(s t:state 64 F)
tab keys nodes order cap rows total arr st pad out:
database_index_owned s tab keys nodes order cap rows (database_row_address arr total) ->
rows<total -> 2*total+2<=cap ->cap<dimword 64 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd database_rows,s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)(database_row_address arr total) /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros Index Row Room Cap (hp & Hp & Before & End) Low An Ao M T Arr I St Pad Out As Ap S P O Run.
rewrite db_row_shape in Run.
destruct(seq_done _ _ _ _ Run)as(mid & Hash & Rest).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)
as(args & body & ls & shape & rv & hashed & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(scalar_load_word _ _ _ L)as(n & ->).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & B & _).
assert(HashOwned:database_index_owned mid tab keys nodes order cap rows(database_row_address arr total)).
{ apply(database_owned_above_frame s mid tab keys nodes order cap rows _ Index ltac:(lia) D B).
intros a Above;exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia) Hash). }
pose proof(f_equal (@locals 64 F) Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound (strlit "mpt_hash_scratch") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Out. }
assert(Heap:heap_ptr_at mid hp).
{ unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Hp. }
assert(RowValue:eval mid db_offset=Some(ValWord(slice_address arr(n2w rows)))).
{ apply indexed_eval;unfold has_word;rewrite LocalsSame;assumption. }
assert(Own:database_row_address arr total(slice_address arr(n2w rows)))by(exists rows;auto).
pose proof(w2n_lt tab)as Limit.
destruct(registered_database_set_call mid u tab hp keys nodes order cap rows total out
(slice_address arr(n2w rows))(Var Local(strlit "t"))db_key db_offset _
HashOwned Row Room Cap ltac:(right;lia) ltac:(lia) Heap End Low An Ao Before
(mapped_preserved _ _ _ _ Hash M) ltac:(cbn[eval];rewrite LocalsSame;exact T) Key RowValue Own Put)
as(New & HeapU & Outside).
destruct(assignment_state _ _ _ _ Advance)as(updated & _ & ->).
split;[exact New|split;[exact HeapU|]].
intros a S0 P0 O0 A;change(memory u a=memory s a);rewrite(Outside a(or_introl A)).
exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qzbe3.

Module Qzbe4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzbe2 Qzbe3 Qzbd3 Qz694 Qz3ab Qz5a4 Qz5ae Qz695 Qz189 Qz184 Qz4a Qz159 Qz158 Qzd4 Qz682 Qz9d Qz54a Qz68e Qz683 Qz188 Qz14e.

Open Scope N_scope.

Definition owned_witness_database {F}(s:state 64 F) tab arr n lo hi:Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\allocated_through(w2n order+(cap+1)*8)(globals s) /\
bounded_witness_rows s arr n lo hi.

Lemma owned_witness_database_lookup {F}(s:state 64 F) tab arr n lo hi:
owned_witness_database s tab arr n lo hi ->witness_database_rows s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & _ & _ & Rows).
split;[exact(database_owned_values s tab keys nodes order cap n _ Index)|exact Rows].
Qed.

Local Lemma ready_in_kept_interval {F}(s t:state 64 F) tab keys nodes order cap pos next (bound:word 64):
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
w2n order+(cap+1)*8<=w2n bound ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
ready_routed_table t tab keys nodes order 32 32 cap pos next.
Proof.
intros Ready Hi Dom Endian Keep.
set(bridge:=set_memory(fun a=>if w2n a+8<=?w2n bound then memory s a else memory t a)s).
assert(First:unchanged_around_bytes s bridge(w2n bound)(dimword 64-w2n bound)).
{ intros a [Below|Above];unfold bridge;cbn [set_memory memory].
- rewrite(proj2(N.leb_le _ _) Below);reflexivity.
- pose proof(w2n_lt a);pose proof(w2n_lt bound);lia. }
assert(R:ready_routed_table bridge tab keys nodes order 32 32 cap pos next).
{ exact(ready_after_external_write s bridge tab keys nodes order 32 32 cap pos next
bound (dimword 64-w2n bound) Ready Hi First eq_refl eq_refl). }
apply(ready_after_separated_write bridge t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)R).
- right;change(0+w2n tab<=w2n tab);lia.
- intros a [Impossible|Above];[change(w2n a+8<=0)in Impossible;lia|].
unfold bridge;cbn [set_memory memory].
destruct(N.leb_spec(w2n a+8)(w2n bound))as[Below|];[apply Keep;[exact Above|exact Below]|reflexivity].
- exact Dom.
- exact Endian.
Qed.

Theorem database_owned_interval_frame {F}(s t:state 64 F) tab keys nodes order cap n owns (bound:word 64):
database_index_owned s tab keys nodes order cap n owns ->
w2n order+(cap+1)*8<=w2n bound ->2*n<=cap ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap n owns.
Proof.
intros [Index Registered] Hi Count Dom Endian Keep.
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Sized)].
- split;[left|left;exact Zero].
destruct(proj1(proj1 Layout))as(Head & Node & Tail).
assert(Header:forall off,off<88 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
split;[exact Zero|split;[unfold root_known_empty;rewrite Header by lia;exact Empty|]].
apply(transport_fresh_layout s t tab keys nodes order (n2w 0) 32 32 cap (n2w 1));[|exact Layout].
intros off w Small _ (D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- split.
+ right;exists pos,next;split;[eapply ready_in_kept_interval;eassumption|exact Sized].
+ destruct Registered as[->|Registered];[left;reflexivity|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Node & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite Dom;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];
rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt bound);lia).
assert(IndexBound:w2n i<=cap)by lia.
apply Keep;destruct Lane as[->| ->];rewrite(bounded_node_field _ _ _ _ Fit IndexBound)by reflexivity.
all:change(8*1)with 8;change(8*3)with 24.
all:change(w2n(n2w 8:word 64))with 8;change(w2n(n2w 24:word 64))with 24.
all:lia.
Qed.

Theorem owned_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi (bound:word 64):
owned_witness_database s tab arr n lo hi ->heap_ptr_at s bound ->
allocated_through(w2n bound)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
bounded_witness_rows t arr n lo hi ->owned_witness_database t tab arr n lo hi.
Proof.
intros (keys & nodes & order & cap & Index & Count & (old & Old & Extent) & _)
Hp (frontier & Frontier & Next) Dom Endian Keep Rows.
unfold heap_ptr_at in Hp;rewrite Hp in Old;injection Old as <-.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ bound
Index (proj1 Extent) Count Dom Endian Keep).
- split;[exact Count|split;[|exact Rows]].
exists frontier;split;[exact Frontier|lia].
Qed.
End Qzbe4.

Module Qzbe5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzbe2 Qzbe3 Qzbd3 Qz69c Qz69a Qz69 Qz4a Qz1 Qz2 Qz18 Qz5 Qz3 Qz3ab Qz17c Qz2b5 Qz5f3 Qz26 Qz47 Qz4c Qzbe4.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma descriptor_rows_stay {F}(s t:state 64 F) (arr tab:word 64) count lo hi:
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
destruct(Cell)as[P N];unfold descriptor.
assert(Range0:w2n(slice_address arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(descriptor_offset arr i 8));apply frame_slot_offset;pose proof(w2n_lt tab);lia. }
assert(Range8:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split.
- rewrite Keep;[exact P|rewrite Range0;lia|rewrite Range0;lia].
- rewrite Keep;[exact N|rewrite Range8;lia|rewrite Range8;lia].
Qed.

Theorem returned_witness_database_rows {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi:
mapped s ->database_index_owned s tab keys nodes order cap 0 (database_row_address arr(w2n count)) ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")count ->
has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(row_loop,s)=(None,t) ->
owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao Zero N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
set(owns:=database_row_address arr(w2n count))in *.
set(Inv:=fun(z:state 64 F)i=>
mapped z /\database_index_owned z tab keys nodes order cap i owns /\
allocated_through (w2n order+(cap+1)*8)(globals z) /\
has_word z(strlit "i")(n2w i) /\has_word z(strlit "n")count /\
has_word z(strlit "t")tab /\has_word z(strlit "slice_arr")arr /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
bounded_witness_rows z arr(w2n count)lo hi).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
assert(Loop:forall z u i,Inv z i ->i<=w2n count ->evaluate(row_loop,z)=(None,u) ->
owned_witness_database u tab arr(w2n count)lo hi).
{ intros z;remember(clock z)as fuel;revert z Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z -> u i (Map & Idx & H & Ix & Nn & Tz & Az & Ks & Kp & Ko & Descs) Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst database_rows))as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Clock in E;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd database_rows,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(byte_flow_sound (snd database_rows) eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n count).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Q;subst v;discriminate On))
as(j & n & J & W & Hlt).
unfold has_word in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as <-;injection W as <-.
rewrite w2n_n2w,N.mod_small in Hlt by(pose proof(w2n_lt count);lia);exact Hlt. }
destruct(SeparatedRanges ltac:(lia))as(S & P & O).
destruct(registered_database_iteration (dec_clock z)mid tab keys nodes order cap i(w2n count)arr st pad out
Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next & HeapMid & Keep).
pose proof(evaluate_clock _ _ _ _ R)as ClockBound;change(clock mid<=clock z-1)in ClockBound.
apply(IH(clock mid)ltac:(lia)mid eq_refl u (i+1));[|lia|exact E].
unfold Inv;refine(conj _ (conj Next (conj HeapMid (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
+ exact(mapped_preserved _ _ _ _ R Map).
+ pose proof(nested_stride_sound (strlit "i")(snd database_rows)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "n")(snd database_rows)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "t")(snd database_rows)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "slice_arr")(snd database_rows)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_st")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ks.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_pad")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Kp.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "mpt_hash_scratch")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ko.
+ apply(descriptor_rows_stay z mid arr tab(w2n count)lo hi Fits Descs).
intros a A Before;apply Keep;lia.
- injection E as <-.
assert(Finished:i=w2n count).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(cmp_lower_false z (Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X.
change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-.
rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt count);lia);lia. }
subst i;exists keys,nodes,order,cap;split;[exact Idx|split;[lia|exact(conj H Descs)]]. }
exact(Loop s t 0 Start ltac:(lia) Run).
Qed.
End Qzbe5.

Module Qzbe6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qzbdb Qz7a3 Qz1f7 Qze Qzbe1 Qz7c8 Qz7ab Qz7bc Qz7bb Qz7ca Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz450 Qz171 Qza Qz726 Qz44a Qz81 Qz1c6 Qz1c Qz4a Qz3ab Qzbe4 Qzbd3 Qz4f Qz159 Qz1 Qz5 Qz3 Qz18 Qz1e Qz7b9 Qz1fc Qz278 Qz2ac Qz7c0 Qz23 Qz72a Qz223 Qz9a Qz9 Qze3 Qze7 Qzbe5 Qz51.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Definition valid_input_witness_rows {F}(s:state 64 F)(si arr:word 64) count lo:Prop:=
count<1073741824 /\
memory s(si+n2w 40)%w=panSem.Word arr /\
memory s(si+n2w 48)%w=panSem.Word(n2w count) /\
bounded_witness_rows s arr count lo(w2n si) /\
(0<count ->w2n si+96<=w2n arr).

Definition installed_witness_descriptors {F}(s:state 64 F)(si:word 64) lo:Prop:=
exists arr count,valid_input_witness_rows s si arr count lo /\
allocated_through(w2n arr+16*count)(globals s).

Lemma valid_input_witness_rows_frame {F}(s t:state 64 F)(si arr fin:word 64) count lo:
w2n si+56<=w2n fin ->w2n arr+16*count<=w2n fin ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory s a) ->
valid_input_witness_rows s si arr count lo ->valid_input_witness_rows t si arr count lo.
Proof.
intros Span Extent Keep (Small & A & N & Rows & Lower).
unfold valid_input_witness_rows.
assert(Offset:forall off,off<=48 ->w2n(si+n2w off)%w=w2n si+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt fin);lia).
rewrite !Keep by(rewrite Offset by lia;lia).
repeat split;try assumption.
destruct(N.eq_dec count 0)as[->|Positive];[intros i I;lia|].
apply(descriptor_rows_stay s t arr fin count lo (w2n si) Extent Rows).
intros a At Fit;apply Keep;[specialize(Lower ltac:(lia));lia|exact Fit].
Qed.

Local Lemma returned_tail_actual_state {F}(s t:state 64 F) fn args ret:
evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->
exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)fn vs=Some(body,(ls,sh)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.

Local Theorem host_blob_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1e.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si (w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & body & ls & shape & val & z & last & [= <-] & Look & _ & Call & _ & Cont & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One])))
by(vm_compute;reflexivity).
rewrite C in Look.
pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call)
as(-> & Size & NewHeap & Bytes & Ceiling & NewScratch)
end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after_read:=st)in * end.
pose proof(proj1(path_mapped _ _ _ _ M Cont))as Code.
destruct(returned_tail_actual_state _ _ _ _ _ Tail)
as(vs & body' & ls' & sh' & finish & Args & Lookup & Read & ->).
assert(Actual:vs=[ValWord base;ValWord(n2w(LENGTH input))])
by(exact(f_equal(fun x=>match x with Some v=>v|None=>[] end)(eq_sym Args))).
subst vs.
assert(CallEntry:Qz81.entry_call after_read (strlit "decode_stateless_input")
[RField 0(loc "inp");RField 1(loc "inp")] body' ls' sh').
{ eexists;split;[exact Args|split;[exact Lookup|]].
intro Zero;rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail.
rewrite Args,Lookup,Zero in Tail;discriminate Tail. }
assert(Visit:reached Qz1e.entry_call start body' (set_locals ls'(dec_clock after_read))).
{ eapply reached_child;[exact Cont|eapply called_run;exact CallEntry]. }
assert(Decoder:FLOOKUP guest_table(strlit "decode_stateless_input")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decoder in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as BP LS RT;subst body' ls' sh'|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *.
change(guest_input_length input)with(w2n(n2w(LENGTH input):word 64))in Bytes.
assert(P:has_word entry(strlit "p")base)by reflexivity.
assert(N:has_word entry(strlit "len")(n2w(LENGTH input)))by reflexivity.
change(w2n si<=2952790016)in Ceiling.
destruct(decoded_stateless_witness_rows start entry finish base (n2w(LENGTH input))si scratch si (w2n base)ret
M Visit NewHeap ltac:(lia) Ceiling ltac:(change(FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch));rewrite NewScratch;exact Sc)
(N.le_refl _)ltac:(lia)ltac:(change(w2n si<=4294967296);lia) P N Read)
as(Out & arr & count & Small & A & B & Rows & Older & Alloc).
split;[exact Out|exists arr,count].
exact(conj (conj Small(conj A(conj B(conj Rows Older)))) Alloc).
Qed.

Local Theorem host_decoder_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_decode_host_input)s ->
heap_ptr_at s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(function_body guestFn_decode_host_input,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl Run)as(u & Pre & Tail).
assert(Visit:reached Qz1e.entry_call start host_blob_binding u)
by(eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input(guestHostMemory input)s u Map(conj Oracle Host)Pre)as(O & H).
pose proof(host_precheck_globals s u (strlit "heap_ptr") (proj1 Map)Pre)as Heap.
pose proof(host_precheck_globals s u (strlit "ssz_offs") (proj1 Map)Pre)as Scratch.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(host_blob_installs_witness_descriptors input start u t base scratch ret M Visit
ltac:(unfold heap_ptr_at;rewrite Heap;exact Hp)ltac:(rewrite Scratch;exact Sc)
Low Fit Al O H (eq_trans Shared Dom)Tail).
Qed.

Local Theorem returning_input_call_witness_descriptors input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz1e.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
unfold input_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[pc [ls shape]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Call;[destruct exit|];
try lazymatch type of Run with (Some _,_)=(None,_)=>discriminate Run end.
- assert(Entry:Qz81.entry_call s(strlit "decode_host_input")[]pc ls shape)
by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Call with evaluate(_,?en)=_=>
assert(Visit:reached Qz1e.entry_call start pc en)
by(eapply reached_child;[exact At|eapply called_run;exact Entry])
end.
rewrite C in L;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L)as ->.
lazymatch type of Call with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>
destruct(host_decoder_installs_witness_descriptors input start en u base scratch rv M Visit
Hp Sc Low Fit Al Oracle Host Dom Call)as(-> & Descs)
end.
destruct(negb _)in Run;[discriminate Run|].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Descs].
- destruct(bool_decide _)in Run;[|discriminate Run].
destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact Run].
Qed.

Theorem installed_input_witness_rows input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)input_call s ->
evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qz450.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base(initial_ssz_offset_literal _ _ D)eq_refl At)
as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input)by exact(eq_trans Ffi(entry_ffi_decls _ _ _ D)).
exists base;split;[exact Hp|].
exact(returning_input_call_witness_descriptors input start s t base scratch M At Hp Sc Low Fit Align
ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D))Run).
Qed.
End Qzbe6.

Module Qzbe7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8df Qz6ad Qz625 Qz624.
Example block_digit_init_exclusion:
forallb(excluded_entry block_allocation_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_digit_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark after_init_name a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ block_digit_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_digit_workspace {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
block_allocation_mark p=true ->reached Qz1e.entry_call s p u ->
exists ws,FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_digit_block_record (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_digit_block_record (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_digit_block_record workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[exact(Stable p u T6)|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor after_workspace f (w2n ws+640) Cf _ block_allocation_mark (proj2 block_record_floor_checks)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qzbe7.

Module Qzbe8.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qzb6a Qz7c2.
Import Qzbc4 Qz625 Qz624 Qzbe7.
Import Qz6ad.
Example workspace_excludes_decoder:
List.forallb(excluded_entry decode_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_decoder_workspace {F} b(s u:state 64 F)p:code s=guest_table ->decode_mark p=true ->
reached(Seq workspace_start b)s p u ->exists t,evaluate(workspace_start,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ workspace_excludes_decoder workspace_start _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem input_digit_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz1e.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_input_key first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_input_key sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_input_key sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_input_key mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_input_key mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_decoder_workspace _ e u p (proj1 Me) Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(mapped_preserved _ _ _ _ Init Me)as Mf.
refine(runtime_heap_floor after_workspace f (w2n ws+640)(proj1 Mf) _ decode_mark (proj2 input_key_checks) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros z y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf) ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct z;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qzbe8.

Module Qzbe9.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qzbac Qz8e8 Qz17c Qz1c6.
Import Qzbc5 Qzbbf Qzbc6 Qzbc7 Qz876 Qz927 Qz7cb Qzbe6 Qzbe8 Qz625.
Theorem setup_attempt_descriptors input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold heap_ptr_at in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(installed_input_witness_rows input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold heap_ptr_at in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists (w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz159.
Import Qz170 Qz74 Qz50 Qz55 Qz4f5 Qz42 Qz18 Qz51 Qz708.
Import Qz7ce Qze6 Qz383.
Import Qz90 Qz8f Qz56.
Import Qz7cf Qz75 Qz70.
Import Qz7d0.
Import Qz7d1 Qz9f Qz374 Qzab Qz1c6 Qz4d Qz6c Qz63 Qz67.
Import Parameters.
Import Qz7d2 Qz4a.
Import Qz698 Qz7d3 Qz7d4 Qze7 Qz416 Qz1c6 Qz82 Qz2b5 ProtectedGlobal Qz42 Qz8f Qz2f Qz2ac Qz7 Qz173.
Import alignment.
Import Qz7d5 Qz2cb.
Import Qz7d6 Qz6 Qz2.
Import Qz7d7 Qz40 Qz55.
Import Qz7d8.
Theorem validated_headers_preserve_cell {F}(s t:state 64 F) hp fp sp st pad a ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hp ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O St Pad As Ap S B Low E;destruct(returning_header_count _ _ _ E) as(n & N & Cap).
destruct(allocated_header_arrays s t n hp ret (proj1 M) N (proj1 P) (proj1(proj2 O)) E)
as(b & last & Body & Mem & Hs & Hashes & Nb & Ph & _ & Hroom & Droom & Limit & Cb & Db & Gb & End).
set(hashes:=heap_next hp(n2w(w2n n*8+8))) in *;set(top:=heap_next hashes(n2w(w2n n*32+32))) in *.
assert(Mb:mapped b) by(split;[exact Cb|rewrite Db;exact(proj2 M)]).
assert(Keep:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gb,!FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pb:arena_pointers b top fp sp).
{ split;[exact Ph|];split;rewrite Keep by discriminate;apply P. }
assert(Ob:ordered_arenas top fp sp).
{ destruct O as(Base & Hi & Fp & Sp & Hsp & Ah & Af & Asp);change(w2n top<=scratchStart) in Limit.
repeat split;try assumption;try lia;apply aligned_align. }
assert(Nc:has_word b(strlit "n")(n2w(w2n n))) by(rewrite n2w_w2n;exact Nb).
destruct(parsed_header_array_frame b last hp hashes top fp sp (w2n n) st pad a ret Mb Pb Ob Hs Hashes Nc Cap
ltac:(rewrite Keep by discriminate;exact St) ltac:(rewrite Keep by discriminate;exact Pad) As Ap S B Low Hroom Droom Body)
as(fin & Grow & Pf & Of & Saved).
unfold memory_globals in End;injection End as Mt Gt.
exists fin;split;[lia|];split;[unfold arena_pointers;rewrite Gt;exact Pf|];split;[exact Of|rewrite Mt,Saved,Mem;reflexivity].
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz159.
Import Qz170 Qz74 Qz50 Qz55 Qz4f5 Qz42 Qz18 Qz51 Qz708.
Import Qz7ce Qze6 Qz383.
Import Qz90 Qz8f Qz56.
Import Qz7cf Qz75 Qz70.
Import Qz7d0.
Import Qz7d1 Qz9f Qz374 Qzab Qz1c6 Qz4d Qz6c Qz63 Qz67.
Import Parameters.
Import Qz7d2 Qz4a.
Import Qz698 Qz7d3 Qz7d4 Qze7 Qz416 Qz1c6 Qz82 Qz2b5 ProtectedGlobal Qz42 Qz8f Qz2f Qz2ac Qz7 Qz173.
Import alignment.
Import Qz7d5 Qz2cb.
Import Qz7d6 Qz6 Qz2.
Import Qz7d7 Qz40 Qz55.
Import Qz7d8.
Import Qz7cc Qz7cd Qzbea Qz4a Qz3ab.
Import Qz44f Qz44e Qz17c Qz41a.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key (strlit "keccak_st") after_keccak_init headers_body &&
keeps_key (strlit "keccak_pad") after_keccak_init headers_body = true.
Proof. vm_compute;reflexivity. Qed.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cc Qz4c.
Definition headers_body:=function_body guestFn_validate_headers.
Definition headers_result_shape:=Comb [One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh") headers_result_shape (strlit "validate_headers")
[header_load(strlit "si")72;header_load(strlit "si")80] headers_after.
Proof. reflexivity. Qed.
Import Qzbc6 Qz876 Qz7cd Qz7cc.
Lemma setup_reads_payload {F}(s u:state 64 F) p si pl:
reached attempt_body s p u ->tail_marker p=true ->
has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\has_word v(strlit "pl")pl /\has_word v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(scalar_load_word _ _ _ H) as(ptr & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 0) Si) H) as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply bind_same|apply bind_other;[discriminate|exact Si]]].
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More) as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;injection H as <- end;exact More.
Qed.
Theorem setup_passes_headers {F}(s u:state 64 F) p si:
code s=guest_table ->has_word s(strlit "si")si ->
reached attempt_validation s p u ->tail_marker p=true ->
exists arr n en mid ret,
gas_cell s si 72=panSem.Word arr /\gas_cell s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\has_word en(strlit "arr")arr /\has_word en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _) end.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")72)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")80)) as[b|] eqn:B;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(arr & ->);destruct(scalar_load_word _ _ _ B) as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E) as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v)) in V;injection V as <- end.
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) A)|].
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) B)|].
repeat split;assumption || reflexivity.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz159.
Import Qz170 Qz74 Qz50 Qz55 Qz4f5 Qz42 Qz18 Qz51 Qz708.
Import Qz7ce Qze6 Qz383.
Import Qz90 Qz8f Qz56.
Import Qz7cf Qz75 Qz70.
Import Qz7d0.
Import Qz7d1 Qz9f Qz374 Qzab Qz1c6 Qz4d Qz6c Qz63 Qz67.
Import Parameters.
Import Qz7d2 Qz4a.
Import Qz698 Qz7d3 Qz7d4 Qze7 Qz416 Qz1c6 Qz82 Qz2b5 ProtectedGlobal Qz42 Qz8f Qz2f Qz2ac Qz7 Qz173.
Import alignment.
Import Qz7d5 Qz2cb.
Import Qz7d6 Qz6 Qz2.
Import Qz7d7 Qz40 Qz55.
Import Qz7d8.
Import Qz7cc Qz7cd Qzbea Qz4a Qz3ab.
Import Qz44f Qz44e Qz17c Qz41a.
Local Opaque guestAst evaluate functions.
Import Qzbeb Qz8e8 Qzbec Qz876 Qz881.
Theorem setup_header_workspace {F}(s u:state 64 F) p si pl high st pad out:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qz7cc.attempt_validation s p u ->tail_marker p=true ->
exists v,reached Qz7cd.headers_after v p u /\mapped v /\database_workspace v high st pad out /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M ((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out) Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(setup_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
split;[etransitivity;[exact(run_keeps_key _ _ Ts (_,en) (proj1 Me) Ks _ _ Run)|cbn [snd];rewrite G;exact St]|].
split;[etransitivity;[exact(run_keeps_key _ _ Tp (_,en) (proj1 Me) Kp _ _ Run)|cbn [snd];rewrite G;exact Pad]|].
etransitivity;[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me) eq_refl _ _ Run)|cbn [snd];rewrite G;exact Out]. }
split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qzbed.

Module Qzbee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
Import Qz842.
Lemma store_offset_interval {F} keys:forall off tail (s t:state 64 F) scratch (v:string->word 64) ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->has_word s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off \/ w2n scratch+off+8*N.of_nat(List.length keys)<=w2n a ->memory u a=memory s a) /\
(forall root start,reached root start (store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Run).
destruct(stored_word s b _ (loc k) _ (v k) (scratch_field_address s scratch off G)(L k (or_introl eq_refl)) Put) as(_ & W & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G) ltac:(intros key K;unfold has_word;rewrite Loc;apply L;right;exact K) ltac:(lia) Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off) by(apply frame_slot_offset;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by(left;lia);exact W|exact Fields]|].
split;[|split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body]].
intros a B;cbn [List.length] in B;rewrite Nat2N.inj_succ in B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n) in Eq;lia.
Qed.
End Qzbee.

Module Qzbef.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz842 Qz843 Qz79c Qz79b Qz1c6 Qz82 Qz4f5 Qz55 Qz2ac Qz8f.
Import Qz844 Qzbee.
Theorem checked_request_frame {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached Qz1e.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached Qz1e.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len /\(forall addr,w2n scratch+24<=w2n addr ->memory b addr=memory s addr).
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_offset_interval new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & Keep & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached Qz1e.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|];split;[exact A|];split;[exact B|];split;[exact D|].
intros addr High;rewrite(f_equal fst Clean:memory b=memory c);apply Keep;right;change(w2n scratch+0+24<=w2n addr);lia.
Qed.
End Qzbef.

Module Qzbf0.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qz1f0 Qz362 Qz1f1 Qz1c5 Qz1c4 Qz320 Qze0 Qz81 Qze7 Qzd0 Qz5 Qz3 Qz9e Qz50 Qz51 Qz8c Qz1 Qzd4 Qz55 Qz5c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition decoder:=function_body guestFn_decode_payload.
Definition gas_store:=Store(increment(strlit "pl")(n2w 88)) gas_expression.
Definition field_mark(p:prog 64):=match p with Seq(Store(Op Add [Var Local k;panLang.Const off]) _) _=>
bool_decide(k=strlit "pl" /\ off=n2w 88)|_=>false end.




Fixpoint protects_field (key:mlstring) (slot:word 64) (p:prog 64):bool:=
match p with
| Seq(Store(Op Add [Var Local k;panLang.Const off])(Op _ _)) q=>
bool_decide(k=key /\ off<>slot) && protects_field key slot q
| panLang.Return(Var Local k)=>bool_decide(k=key)
| _=>false end.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz1f1 Qz1f0 Qz8c Qz4c Qz50.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz7c9 Qz23 Qza Qz278.
Import Qz7ca Qz7c8 Qz1f7 Qz7e1 Qz7e2 Qz844 Qz51 Qz4f.
Import Qz845 Qzbef Qz79b Qze0 Qz788 Qz8c Qz2e9 Qz79d Qz9e Qz7c6 Qze1 Qzf7 Qz2ac.
Local Opaque guestAst evaluate_decls.
Import Qzbf0 Qz7e3 Qz793 Qz790 Qz50 Qzd4 Qz362 Qz321.
Import Qz30f Qz56 Qz82 Qz4f5 Qz55 Qz791.
Definition gas_check_body:=function_body guestFn_check_gas_limit.
Definition delta_checks:=match gas_check_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma passing_zero_return_guard {F} g tail(s t:state 64 F) v:v<>ValWord(n2w 0) ->
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0))) panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros NZ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|] eqn:Test;try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip) in E;auto.
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;try discriminate E;exfalso;apply NZ;congruence.
Qed.


Definition udiv_tail:=match function_body guestFn_udiv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma udiv_nonzero_frame {F}(s t:state 64 F) ret a b:code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->b<>n2w 0 ->
evaluate(function_body guestFn_udiv,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C A B NZ E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,B in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,udivmod_declaration in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(nonzero_division_data en z _ b C eq_refl NZ Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound udiv_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
Theorem gas_check_frame {F}(s t:state 64 F) parent ret:code s=guest_table ->has_word s(strlit "parent_gas_limit")parent ->
evaluate(gas_check_body,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C P E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v parent (n2w 1024) C eq_refl eq_refl ltac:(discriminate) Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound delta_checks eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz88b Qz8c Qz88c Qz4c.
Import Qz88d Qzbf1 Qz4f.
Definition gas_limit_args:= [header_load(strlit "pl")88;header_load(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz88b Qz8c Qz88c Qz4c.
Import Qz88d.
Definition layout_view {F} (s:state 64 F) l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz88b Qz8c Qz88c Qz4c.
Import Qz88d.
Import Qzbc6 Qz876 Qzbf3.
Definition setup_suffix {F}(a b:prog 64)(s:state 64 F) p u:
tail_marker(Seq a b)=false ->code s=guest_table -> excludes_site tail_marker outside_array_callers a=true ->
reached(Seq a b)s p u -> tail_marker p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition setup_gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->tail_marker p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma setup_layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->setup_gas_layout_path b ->setup_gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_prefix a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(setup_suffix _ _ _ _ _ Off C X R Mark) as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C) Tail Mark) as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans (H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma setup_layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->setup_gas_layout_path b ->setup_gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply setup_layout_prefix;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as [->| ->];unfold layout_view;cbn [set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_guard a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->is_raise_guard a=true ->setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X G P;apply setup_layout_prefix;[exact Off|exact X| |exact P];intros F s t E;destruct(raise_guard_completed _ G _ _ _ E (or_introl eq_refl)) as(_ & ->);red;reflexivity.
Qed.
Theorem setup_header_gas_layout:setup_gas_layout_path headers_after.
Proof.
unfold headers_after,Qz7cc.attempt_validation,attempt_body,function_body,guestFn_run_attempt;cbn iota.
apply setup_layout_decl;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_decl;[auto|].
apply setup_layout_global;[auto|];apply setup_layout_global;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz88b Qz8c Qz88c Qz4c.
Import Qz88d Qzbf1 Qz4f.
Import Qz876 Qzbc6 Qzbf2 Qzbf4.
Theorem setup_database_frame {F}(s u:state 64 F)p pl:
code s=guest_table ->has_word s(strlit "pl")pl ->
reached payload_gas_suffix s p u ->tail_marker p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\has_word v(strlit "pl")pl /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock) end.
cbn [gas_limit_args extra.OPT_MMAP] in Args;destruct(eval s(header_load(strlit "pl")88)) as[a|] eqn:A;[|discriminate Args];
destruct(eval s(header_load(strlit "parent")104)) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ A) as(lim & ->);destruct(scalar_load_word _ _ _ B) as(parent & ->).
assert(Fn:FLOOKUP guest_table(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(gas_check_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st) in * end.
match goal with Body:evaluate(gas_check_body,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(gas_check_frame en mid parent rv C eq_refl Body) as Data;
assert(Cb:code bound=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv) by(unfold bound;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
destruct(setup_suffix gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark) as(v & Passed & R).
pose proof(fallthrough_raise_guard _ _ _ _ _ Passed) as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply bind_other;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(gas_check_body,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body)) end|].
intros l Ne;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qzbf5.

Module Qzbf6.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz981 Qz7e0 Qz7c6 Qz844 Qz993 Qz992.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz994 Qz7ba Qz7a3 Qz1f7 Qze Qz7b9 Qz7ab Qz171.
Import Qz995 Qz7bd Qz7bc Qz7bb Qz1fc Qz726 Qza Qz204 Qz9 Qz9a.
Import Qzba1 Qz7e4 Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a Qz7e9 Qz7e8 Qz17c Qz2b5 Qz1c.
Import Qzba2 Qzba3 Qz7fa Qz77f Qz992 Qz837 Qz80f Qz7f8 Qz76 Qz3ab.
Local Opaque guestAst evaluate_decls.
Import Qzba4 Qz7e7 Qz7e6 Qz7e5.
Import Qzba7 Qz41a Qz44f Qz63.
Import Qz7cb Qz7cc Qz7cd Qzbeb.
Import Qz88d.

Import Qzbf2 Qzbf3 Qzbf4 Qzbf5 Qz881 Qz876.
Theorem setup_after_headers_database {F}(h u:state 64 F)p si pl high st pad out:
mapped h ->database_workspace h high st pad out ->has_word h(strlit "si")si ->has_word h(strlit "pl")pl ->
reached Qz7cd.headers_after h p u ->tail_marker p=true ->
exists b,reached db_bindings b p u /\mapped b /\database_workspace b high st pad out /\has_word b(strlit "si")si /\has_word b(strlit "pl")pl /\memory b=memory h.
Proof.
intros M (Arena & Floor & St & Pad & Out) Si Pl Rest Mark.
destruct(setup_header_gas_layout _ h u p (proj1 M) Rest Mark) as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal (fun x=>fst(fst(fst x))) (View l (strlit "heap_ptr") N P ltac:(discriminate) ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal (fun x=>snd(fst(fst x))) (View (strlit "si") g ltac:(discriminate) ltac:(discriminate) B N)). }
pose proof(View (strlit "si")(strlit "heap_ptr") ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) as Fixed.
pose proof(f_equal (fun x=>snd(fst x)) Fixed) as Mem;change(memory v=memory h) in Mem.
pose proof(f_equal snd Fixed) as Dom;change(memaddrs v=memaddrs h) in Dom.
assert(Cv:code v=guest_table) by(rewrite <-(reached_code _ _ _ _ R),(reached_code _ _ _ _ Rest);apply M).
assert(Pv:has_word v(strlit "pl")pl) by(unfold has_word;rewrite L by discriminate;exact Pl).
destruct(setup_database_frame v u p pl Cv Pv R Mark) as(b & Rb & Mb & Gb & Pb & Db & Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=guest_table) by(rewrite <-(reached_code _ _ _ _ Rb),(reached_code _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold arena_pointers;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold has_word;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
End Qzbf6.

Module Qzbf7.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Import Qz876 Qzbc6 Qz883.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->tail_marker p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,Qz81.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem setup_database_pair_frame {F}(s u:state 64 F)si n m high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists z,reached code_database_tail z p u /\mapped z /\database_workspace z high st pad out /\
(forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(setup_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(database_record_frame b last si 56 m (w2n si) high st pad out (strlit "codedb") q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End Qzbf7.

Module Qzbf8.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Import Qz883 Qz889 Qz8f Qz7 Qz88d Qz1e.
Import Qzbf4 Qzbf7 Qz88f Qzbc6 Qz876 Qz88e Qzae5 Qz6ad.
Theorem setup_state_init_layout {F}(s u:state 64 F)high p:
mapped s ->guest_arenas s ->allocated_through high(globals s) ->reached code_database_tail s p u ->tail_marker p=true ->
exists z,reached after_state_setup z p u /\mapped z /\locals z=locals s /\guest_arenas z /\allocated_through high(globals z) /\
forall a,sourceBase<=w2n a ->w2n a+8<=high ->memory z a=memory s a.
Proof.
intros M A Floor Path Mark;rewrite state_setup_shape in Path.
destruct(setup_suffix (discard "state_init" state_setup_args) after_state_setup s p u eq_refl (proj1 M) eq_refl Path Mark) as(z & Init & Rest).
exists z;split;[exact Rest|];split;[exact(mapped_preserved _ _ _ _ Init M)|].
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I) as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
split;[reflexivity|].
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
destruct(state_init_allocation_floor (set_locals ls(dec_clock s)) mid high val M A Floor Call) as(Az & Fz).
split;[exact Az|];split;[exact Fz|];intros a Lo Hi.
destruct Floor as(hp & Hp & Bound & Cap).
assert(F0:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact Hp|lia]).
exact(state_init_preserves_input (set_locals ls(dec_clock s)) mid a val M A Lo F0 Call).
Qed.
Example setup_tail_spine:
forallb(excluded_entry tail_marker after_init_name)(functions guestAst)=true /\
checked_spine tail_marker after_init_name after_state_setup=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma setup_tail_state {F}(s t:state 64 F):
code s=guest_table ->reached after_state_setup s initialized_attempt_tail t ->s=t.
Proof.
intros C R;exact(spine_site_unique tail_marker after_init_name (proj1 setup_tail_spine) after_state_setup s s t initialized_attempt_tail (proj2 setup_tail_spine) C eq_refl (reached_root _ _) R).
Qed.
End Qzbf8.

Module Qzbf9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzbe5 Qzbe3 Qzbd3 Qzbe2 Qz69c Qz69a Qz31 Qz20 Qz55 Qz87d Qz87b Qz5b9 Qz607 Qz4d Qz67 Qz1 Qz5 Qz3 Qz18 Qz42 Qz2b5 Qz3ab Qz5f3 Qz150 Qz694 Qzd4 Qz184 Qz5a4 Qz69 Qz189 Qz4f Qz159.

Import Qzbe4.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returned_registered_database_fill {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "n")count ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as Result _;subst r;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Tb:has_word b(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
pose proof(returned_witness_database_rows b u tab keys nodes order cap count arr st pad out lo hi
M (conj Index(or_introl eq_refl)) Heap Low An Ao (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) Tb
ltac:(apply bind_other;[discriminate|exact Arr])
St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Loop)as Registered.
pose proof(framed_sound(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as Value Final;subst ret z.
exact(conj eq_refl Registered).
Qed.

Local Example witness_table_constructor:
FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_registered_database_tail {F}(s t:state 64 F) tab cap count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")count ->has_word s(strlit "slice_arr")arr ->
2*w2n count+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Hp Range Al Cp N Arr Bounds St Pad Out As Ap SeparatedRanges KeyFit Fits Rows Run.
rewrite database_fill_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & val & mid & z & Args & Lookup & Call & Fill & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),witness_table_constructor in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st0)=_=>set(entry:=st0)in * end.
destruct(new_witness_database entry mid tab(w2n count)cap val M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)
by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(constructor_storage_frontier entry mid tab(n2w 32)(n2w cap)(ValWord tab)
(proj1 M)Hp(proj2 Range)eq_refl eq_refl
ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)
as(ks & ns & os & frontier & Ks & Ns & Os & _ & An & Ao & Front & _ & Space).
rewrite Cap in Space.
assert(Layout:insertion_table_layout mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_ & _ & L)|(pos & next & _ & B & _)];[exact(proj1 L)|lia]. }
destruct Layout as(_ & Low & _ & _ & _ & _ & _ & [_ K] & [_ N0] & _ & [_ O0]).
rewrite K in Ks;injection Ks as <-;rewrite N0 in Ns;injection Ns as <-;rewrite O0 in Os;injection Os as <-.
destruct(address_header_floor entry mid tab(ValWord tab)M Hp (proj2 Range)Call)
as(stop & Pstop & _ & Limit).
unfold heap_ptr_at in Front;rewrite Front in Pstop;injection Pstop as <-.
assert(Heap:allocated_through (w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(Tb:has_word b(strlit "t")tab)by apply bind_same.
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Kc;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Kc entry mid _ (proj1 M)Call). }
assert(RowsB:bounded_witness_rows b arr(w2n count)lo hi).
{ apply(descriptor_rows_stay s b arr tab (w2n count)lo hi Fits Rows);intros a _ Before;exact(Old a Before). }
destruct(returned_registered_database_fill b z tab keys nodes order cap count arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Call M)Index Heap ltac:(lia) An Ao
ltac:(apply bind_other;[discriminate|exact N]) Tb ltac:(apply bind_other;[discriminate|exact Arr])
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)
As Ap SeparatedRanges KeyFit Fits (proj1 Bounds) ltac:(change(cap<18446744073709551616);lia) RowsB Fill)
as(Value & Final).
exact(conj Value Final).
Qed.


Theorem returned_registered_nodedb {F}(s t:state 64 F) tab count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w count) ->count<1073741824 ->has_word s(strlit "slice_arr")arr ->
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr count lo hi.
Proof.
intros M Hp Range Al N Small Arr Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4))(Seq db_capacity db_tail),s)=
(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as Val _;subst r;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
destruct(witness_capacity_falls_through b mid count
ltac:(apply bind_other;[discriminate|exact N])(bind_same _ _ _)Small Loop)as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false)(fun _ H=>False_rect _ ltac:(discriminate H))
db_capacity eq_refl b mid None (proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals mid=globals s)in Gl.
assert(Width:w2n(n2w count:word 64)=count)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(count<18446744073709551616);lia]).
assert(Descs:bounded_witness_rows mid arr count lo hi)
by(unfold bounded_witness_rows,descriptor in *;rewrite Mem;exact Rows).
assert(ArrB:has_word b(strlit "slice_arr")arr)by(apply bind_other;[discriminate|exact Arr]).
assert(ArrM:has_word mid(strlit "slice_arr")arr)
by(unfold has_word;rewrite(framed_sound(strlit "slice_arr")db_capacity eq_refl b mid None Loop Logic.I);exact ArrB).
destruct(returned_registered_database_tail mid z tab cap(n2w count)arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Loop M)ltac:(unfold heap_ptr_at;rewrite Gl;exact Hp)Range Al Cp Count
ArrM
ltac:(rewrite Width;exact Bounds)
ltac:(rewrite Gl;exact St)ltac:(rewrite Gl;exact Pad)ltac:(rewrite Gl;exact Out)
As Ap ltac:(rewrite Width;exact SeparatedRanges) KeyFit ltac:(rewrite Width;exact Fits)ltac:(rewrite Width;exact Descs)Body)as(V & Owned).
rewrite Width in Owned;exact(conj V Owned).
Qed.
End Qzbf9.

Module Qzbfa.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz87a Qzbf9 Qzbd3 Qz159 Qz4f Qz18 Qz81 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qzd4 Qz1c5 Qz34 Qz1c4 Qz64 Qz69.

Import Qzbe4.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returned_registered_database_call {F}(s t:state 64 F)
(si arr tab st pad out:word 64) off n lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
gas_cell s si off=panSem.Word arr ->gas_cell s si(off+8)=panSem.Word(n2w n) ->
n<1073741824 ->w2n arr+16*n<=w2n tab ->bounded_witness_rows s arr n lo hi ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<n ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
Qz81.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr n lo hi.
Proof.
intros M Si Ptr Count Small Fits Rows Hp Range Align St Pad Out As Ap SeparatedRanges KeyFit
(args & Args & Look & _) Run.
cbn [witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(header_load(strlit "si")off))as[x|]eqn:X in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8)))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ Y)as(count & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off)Si) X)as A.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8))Si) Y)as B.
change(gas_cell s si off=panSem.Word base)in A.
change(gas_cell s si(off+8)=panSem.Word count)in B.
rewrite Ptr in A;injection A as <-.
rewrite Count in B;injection B as <-.
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u) in * end.
exact(returned_registered_nodedb entry t tab n arr st pad out lo hi ret
M Hp Range Align eq_refl Small eq_refl Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run).
Qed.
End Qzbfa.

Module Qzbfb.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzbe4 Qzbe5 Qzbd3 Qz880 Qz881 Qz87a Qz34 Qz3ab Qz159 Qz4f Qz18 Qz81 Qz5 Qz3 Qz1 Qz150 Qz1c Qz4a Qze7 Qzd4 Qz1c5 Qz64.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem code_database_retains_witness_owner {F}(s t:state 64 F)
(si tab descriptors codebase st pad out:word 64) n m lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
heap_ptr_at s codebase ->sourceBase<=w2n codebase<=w2n heap_limit ->w2n codebase mod 8=0 ->
gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
(0<n ->w2n st+200<=w2n descriptors /\w2n pad+136<=w2n descriptors /\w2n out+32<=w2n descriptors) ->
w2n descriptors+16*n<=w2n codebase ->
owned_witness_database s tab descriptors n lo hi ->
Qz81.entry_call s(strlit "nodedb_build")(witness_database_args 56)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
owned_witness_database t tab descriptors n lo hi.
Proof.
intros M Si Hp Fit Align Count Small St Pad Out As Ap GapSt GapPad GapOut Separated Array Owner Entry Run.
assert(Keep:forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n codebase ->memory t a=memory s a).
{ intros a A B C D.
exact(proj1(proj2(returned_stored_database s t si 56 m codebase st pad out a p ls rt ret
M Si Count Small Hp Fit Align St Pad Out As Ap A B C D Entry Run))). }
pose proof Entry as(args & Args & Look & Fuel).
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(database_return_floor (set_locals ls(dec_clock s))t(w2n codebase)ret M
ltac:(exists codebase;split;[exact Hp|lia])Run)as Floor.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(owned_witness_database_keeps s t tab descriptors n lo hi codebase Owner Hp Floor Dom Endian).
- intros a Above Below;apply Keep;lia.
- destruct(owned_witness_database_lookup s tab descriptors n lo hi Owner)as(_ & Rows).
destruct(N.eq_dec n 0)as[->|Positive];[intros i Below;lia|].
destruct(Separated ltac:(lia))as(A & B & C).
apply(descriptor_rows_stay s t descriptors codebase n lo hi Array Rows).
intros a Above Below;apply Keep;lia.
Qed.
End Qzbfb.

Module Qzbfc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Lemma binding_returns_with_clock {F} root (start s t:state 64 F) key sh f args q ret:
reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros At Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;split;reflexivity]]]]]].
Qed.
End Qzbfc.

Module Qzbfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Definition block_read_layout {F}(s:state 64 F)(hp bs tab:word 64):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(empty_owned_table s hp tab 20 24 no_segments \/live_heap_table s hp tab 20 24).
End Qzbfd.

Module Qzbfe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz8f3 Qz8de Qz44f.
Import Qzbfd.
Theorem first_block_read_layout {F}(s t:state 64 F)hp bs tab ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->
empty_owned_table s hp tab 20 24 no_segments ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\block_read_layout t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(empty_block_read_frame s t bs tab hp 20 24 ret M B Slot Initial Run)as(G & Live & _).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
change(empty_owned_table(state_frame s)hp tab 20 24 no_segments)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell.
change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
refine(empty_setter_outside en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half) _ v Me T V Zero Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay Body _ _).
left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End Qzbfe.

Module Qzbff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Theorem live_block_read_fields {F}(s t:state 64 F)bs tab hp key ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
live_heap_table s hp tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall ks ns ord cap pos next,ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 tab /\live_heap_table t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,ready_routed_table en tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact R. }
destruct(insert_live_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 Live He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (function_body guestFn_record_pre_state_read,s) (proj1 M) (proj2(block_read_keys _ (or_intror eq_refl))) _ _ Run);exact Bs.
- split;[|change(live_heap_table(state_frame t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell;change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half) next hp key (n2w 1) v bs 80 Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo ltac:(lia) ltac:(lia) _ Body _ _).
+ right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold table_outside_segment,segment_apart;repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzbff.
