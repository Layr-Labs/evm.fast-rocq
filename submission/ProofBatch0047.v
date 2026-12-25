From Candidate Require Import ProofBatch0044 ProofBatch0007 ProofBatch0000 ProofBatch0004 ProofBatch0029 ProofBatch0036 ProofBatch0025 ProofBatch0045 ProofBatch0002 ProofBatch0028 ProofBatch0010 ProofBatch0026 ProofBatch0038 ProofBatch0005 ProofBatch0022 ProofBatch0003 ProofBatch0024 ProofBatch0034 ProofBatch0032 ProofBatch0027 ProofBatch0033 ProofBatch0006 ProofBatch0014 ProofBatch0046 ProofBatch0042 ProofBatch0037 ProofBatch0040 ProofBatch0041 ProofBatch0021 ProofBatch0011 ProofBatch0020 ProofBatch0016 ProofBatch0001 ProofBatch0039 ProofBatch0023 ProofBatch0008 ProofBatch0031 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qza00.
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
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz9b5 Qz9bb.
Theorem matched_leaf_path_root {F}(s t:state 64 F) h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\path_returned_root t h n.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & [Z|In] & Paths & High) Nz Tag Nd P L E;[contradiction|].
pose proof(proj1(Graph n In)) as T;rewrite Tag in T.
assert(K:kinds n=leaf_block) by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz9ab.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz378.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live n [48;56] leaf_probe (Some(panSem.Return ret)) ltac:(lia) Blocks In Offs Paths High E W) as(New & After).
split;[exact R|];exists hp,out,dst,sec,live,kinds;rewrite G.
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Frame;[exact Secure| |];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Above n In);lia.
Qed.
End Qza00.

Module Qza01.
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
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97c Qz97d.
Import Qz415 Qz4bb.
Theorem continuing_leaf_probe {F}(s t:state 64 F):
code s=guest_table ->evaluate(leaf_probe,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\locals t=locals s.
Proof.
intros C E;let p:=eval hnf in leaf_probe in lazymatch p with If ?g ?b panLang.Skip=>change(evaluate(If g b panLang.Skip,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;auto].
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & u & Args & L & Compare & Q & ->).
rewrite C in L;pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt L (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Q with evaluate(If ?g ?yes panLang.Skip,?en)=_=>set(entry:=en) in *;set(arm:=yes) in Q end.
rewrite evaluate_eqn in Q;cbn [evaluate_body] in Q;destruct(eval entry _) as[[[v]| |]|];try discriminate Q.
destruct(negb _);[exfalso;exact(return_never_normal arm eq_refl entry u Q)|].
rewrite(evaluate_eqn panLang.Skip) in Q;injection Q as <-.
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]].
unfold leave_local,entry;cbn [set_var set_locals locals];apply restore_single.
Qed.
End Qza01.

Module Qza02.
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
Theorem insert_stored_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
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
- injection Run as -> <-;exists node;apply(matched_leaf_path_root en mid h node ptr size ret C);[apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))|exact Nz|exact Tag|exact Nd|exact P|exact Ln|exact Probe].
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
apply(leaf_path_prefix start mid z h hp live kinds ek el rk rl ptr size ret M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End Qza02.

Module Qza03.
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
Lemma invalidate_split_pool {F}(s t:state 64 F) h hp live kinds node:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->split_path_pool t h hp live kinds /\locals t=locals s /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros C Pool In N E;pose proof Pool as(out & dst & sec & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Paths & High).
destruct(invalidate_call_words s t node C N E) as(G & Store).
destruct(invalidate_footprint s t node C N E) as(Loc & Away).
pose proof(proj1 Blocks node In) as Fit;pose proof(w2n_lt hp) as Limit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq) as V;rewrite frame_slot_offset in V by lia;
destruct(decide(n=node)) as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ assert(Child:forall a,live_child live(theWord(memory s a)) ->live_child live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln) as(T & Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off [8;16;24] ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:writes_within(node_changed node [8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(pool_node_change s t h hp live kinds node [8;16;24] invalidate_site Pool In Offs E G Post W) as(Ready & Keep);auto.
Qed.
Lemma assign_stored_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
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
destruct(insert_stored_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & -> & Post).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Definition leaf_row_keys {F}(s:state 64 F) key len level ptr size:=has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size.
Theorem stored_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_choice,s)=(None,t) ->exists r,has_word t(strlit "r")r /\path_returned_root t h r /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) E;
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
destruct(assign_stored_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Choice) as(r & R & Ready).
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Ready|]].
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qza03.

Module Qza04.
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
Import Qza03 Qz9e1 Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997.
Theorem stored_leaf_root_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) E.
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
destruct(stored_leaf_dispatch start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice) as(r & R & Ready & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
destruct(path_null_relink last _ h r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Ready (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.
End Qza04.

Module Qza05.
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
Lemma one_stored_leaf_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_leaf_root_row start (dec_clock s) u h hp live kinds node key len level ptr size M B Site Nd Slot Pool In Kind Nz Buf Keys Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem stored_leaf_root_insertion {F}(start s t:state 64 F) h hp live kinds node key len level ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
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
destruct(one_stored_leaf_row start entry u h hp live kinds node key len level ptr size M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qza05.

Module Qza06.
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
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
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
Theorem path_insert_leaf_update {F}(start s t:state 64 F) h node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own Cell Nz Tag E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block) by(pose proof(proj1(Graph node In)) as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(stored_leaf_root_insertion start entry z h hp live kinds node key len (n2w 0) ptr size v M B Visit N Pool In Kind Nz Buf0 Keys Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qza06.

Module Qza07.
Import Qz9c4.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Lemma stored_delete_arm {F}(s t:state 64 F) h node:
code s=guest_table ->has_word s(strlit "node")node ->path_returned_root s h node ->evaluate(delete_leaf_arm,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl s t None C E) as Obs.
pose proof(returned_path_frame s t h node delete_leaf_arm None Own E (f_equal fst Obs)(f_equal snd Obs)) as Ready.
destruct(leaf_delete_value s t node C N E) as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply pool_returned_root in Ready as(hp & live & ks & Pool & _);apply pool_returned_root;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import Qz8f3 Qz7 Qz4a Qz973.
Lemma framed_invalidate_reachable_block_table (track:bool) {F}(s t:state 64 F) hdr h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->has_word s(strlit "node")node ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(invalidate_site,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _) Nz N Low Table E;[contradiction|].
destruct(invalidate_call_words s t node C N E)as(G & W).
destruct(invalidate_footprint s t node C N E)as(Loc & Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=trie_block_bytes(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Definition invalidate_reachable_block_table {F} := @framed_invalidate_reachable_block_table true F.
Theorem framed_leaf_delete_row {F}(s t:state 64 F) h node hdr:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Choice).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ne:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node (n2w 0) Ne) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in Choice.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) Choice) as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1)) by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 (n2w 1) val Ne Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
destruct(seq_done _ _ _ _ Rest) as(u & W & Arm).
assert(Nn:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(invalidate_path_result en u h node C Own Nz Nn W) as(Post & Mem & Loc).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Nn).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Arm.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm) as(r & R & Ready).
pose proof(invalidate_reachable_block_table en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl u z None Cu Arm)as Obs.
assert(Tz:sponge_block_table z hdr).
{ apply(sponge_block_table_frame u z hdr hdr Tu (N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Tz|split]].
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "go") delete_leaf_arm eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "top") delete_leaf_arm eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End Qza07.

Module Qza08.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Lemma framed_leaf_descent_end {F}(s mid:state 64 F) h node hdr:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
exists r,has_word mid(strlit "res")r /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1))) by reflexivity;rewrite Go in Run;cbn [bool_decide] in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[v|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct v;try contradiction;discriminate Run.
- destruct(framed_leaf_delete_row (dec_clock entry) u h node hdr C Own Nz Tag Node Top Low Table Row) as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn [stack_guard run_guard eval];rewrite Stack;reflexivity]].
Qed.
Theorem framed_leaf_delete_body {F}(s t:state 64 F) h node hdr ret:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(framed_leaf_descent_end s u h node hdr C Low Table Own Nz Tag Nd D) as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res E) as(-> & ->);exists r;auto.
Qed.

Theorem framed_leaf_delete_wrapper {F}(s t:state 64 F) h node hdr ret:code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_body entry finish h node hdr rv C Low Table Own Nz Tag N Inner) as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|change(sponge_block_table u hdr)].
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem delete_leaf_table_update {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_wrapper entry z h node hdr v (path_code _ _ (proj1 M) _ _ Visit) Low Table Own Nz Tag N Run) as(r & -> & Ready).
exact Ready.
Qed.
End Qza08.

Module Qza09.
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
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz97b Qz974 Qz973.
Import Qz9b1 Qz9b3 Qz9ab Qz9ac.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.


Import Qz9f4 Qz9f3 Qz9f0 Qz9ef Qz9ea Qz8f3 Qz3ab.
Import Qz9e4.
Import Qz921 Qz9da Qz9fc Qz973 Qz9b4 Qza06 Qz9b3 Qz9b5 Qz97b.
Import Qza08 Qz9f5 Qz9ff.
End Qza09.

Module Qza0a.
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
Import Qz9bb Qz50 Qz425 Qz9b7.
Import Qz8f3 Qz9bc.
Import Qz974.
Theorem split_pool_scratch_frame {F}(s t:state 64 F) h hp live kinds hdr p res:
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit ["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
writes_within(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros(out & dst & sec & Ptr & Hash & Idx & Room & Low & KLow & Above & Secure & Blocks & Graph & Paths & High) Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,nibble_slice s key len(w2n hp) ->nibble_slice t key len(w2n hp)).
{ intros key len S;apply(frame_key_slice s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(nibble_cells_below key len (w2n hp)a (proj1 S) Lim Byte);lia. }
assert(Header:forall n,live n ->path_block(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[trie_block_bytes]in Fit;split;rewrite frame_slot_offset by lia;lia. }
split.
- exists out,dst,sec;rewrite (G(strlit "heap_ptr") ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch") ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch") ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split]].
+ apply(heap_frame (trie_graph_assertion kinds live) _ _ _ W);[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);lia.
+ split;[|exact(stored_height_frame s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key & len & P & L & S & Away).
destruct(Header n In K)as(A & B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+ apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+ intros key len ((S & Away) & Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End Qza0a.

Module Qza0b.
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
Import Qz9bb Qz50 Qz425 Qz9b7.
Import Qz8f3 Qz9bc.
Import Qz974.
Import Qz2b5 Qza0a Qz92c.
Theorem framed_delete_push {F} ext(s t:state 64 F) h hp live kinds hdr fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push ext,s)=(None,t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(delete_push_scratch_writes ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(split_pool_scratch_frame s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End Qza0b.

Module Qza0c.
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
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz5d5 Qz9cc Qz964 Qz965 Qza0b.
Example ext_arm_push_route:unique_route [declaration_tail;declaration_tail;binding_tail;conditional_no] extension_push_mark ext_delete_arm(allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_ext_push_fields {F}(start u:state 64 F) node:code start=guest_table ->
reached Qz1e.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(recover_route _ _ _ _ _ _ ext_arm_push_route C At)as(s & Site & Path).
destruct Path as(p & a & [= <-] & First & q & b & [= <-] & Second & r & mid & [= <-] & Bind & v & last & [= <-] & Cond & _ & <-).
assert(Cb:code b=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ C _ _ Site) First) Second)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc & ls & rt & val & z & _ & _ & ->).
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(shaped_one v(eq_sym Sh))as(w & ->);clear Sh end.
do 2 eexists;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem extension_push_arena_frame {F}(start u z:state 64 F) h hp live kinds hdr node:
mapped start ->guest_arenas u ->
reached Qz1e.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->
split_path_pool u h hp live kinds ->sponge_block_table u hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push true,u)=(None,z) ->
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
forall key len,split_buffer u h hp live kinds key len ->split_buffer z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & Bound & Floor & Order & _).
pose proof Pool as(out & dst & sec & Hp & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M At)as(parent & Top).
exact(framed_delete_push true u z h hp live kinds hdr fp sp parent (path_code _ _ (proj1 M) _ _ At) Sp Fp ltac:(lia) Order Top (reached_ext_push_fields start u node (proj1 M) At N) Pool Table Low Run).
Qed.
End Qza0c.

Module Qza0d.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9e1 Qz9fa Qz9b5.
Import Qza07 Qza03 Qz9b9 Qz8f3.
Theorem delete_dispatch_pool_table {F}(s t:state 64 F) h hp live kinds hdr node:
code s=guest_table ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in
has_word t(strlit "k")tag /\has_word t(strlit "go")(n2w 0) /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(dispatch_trace s t node C N Path)as(Nz & _ & Run).
set(pre:=dispatch_locals s tag)in *.
assert(Np:has_word pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(invalidate_split_pool pre t h hp live kinds node C Pool In Np Run)as(P & Loc & Key).
pose proof(invalidate_reachable_block_table pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold has_word;rewrite Loc;reflexivity|split;[unfold has_word;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold has_word;rewrite Loc;exact(dispatch_word_local s tag k w Nk Ng W).
Qed.
End Qza0d.

Module Qza0e.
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
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qza0d Qz9cc.
Import Qz64.
Theorem normal_delete_row_dispatch {F}{origin:prog 64}(start s t:state 64 F) node:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->evaluate(erase_step,s)=(None,t) ->
exists u z,reached origin start kind_dispatch u /\
follows_route dispatch_path erase_step s kind_dispatch u /\evaluate(kind_dispatch,u)=(None,z) /\
t=leave_local(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(path_code _ _ C _ _ Site)as Cs.
destruct(seq_done _ _ _ _ E)as(mid & Reset & Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(assignment_state _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Nd:has_word entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node (n2w 0) Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>
pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(take_false _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Site Edge1) Edge2)as Next.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Next Choice)as(val & fin & Read & Inner & Body & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in *;pose proof(dec_run (strlit "k") One _ p entry (ValWord tag) Read eq_refl)as Edge3 end.
destruct(seq_done _ _ _ _ Body)as(x & Reject & Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(reject_hash_normal pre x tag Cs ltac:(reflexivity) Reject)as(_ & ->).
destruct(seq_done _ _ _ _ Rest)as(u & W & Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity || exact Arm].
unfold dispatch_path;cbn [follows_route].
do 5 (eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End Qza0e.

Module Qza0f.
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
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qza0d Qz9cc.
Theorem reached_extension_delete_dispatch {F}{origin:prog 64}(start row s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start kind_dispatch s ->
follows_route dispatch_path erase_step row kind_dispatch s ->code row=guest_table ->
has_word row(strlit "node")node ->theWord(memory row node)=n2w 2 ->
has_word row(strlit "key")key ->has_word row(strlit "level")level ->has_word row(strlit "klen")len ->has_word row(strlit "top")top ->
split_path_pool row h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table row hdr ->
evaluate(kind_dispatch,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(delete_dispatch_pool_table row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind & Off & P & T & _ & Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _ (n2w 2)(n2w 1) Kind)as G1.
pose proof(branch_guard s _ (n2w 2)(n2w 2) Kind)as G2.
let q:=eval hnf in kind_dispatch in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(take_false _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(take_true _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(extension_delete_arm_cases start s t h hp live kinds hdr node seg sl key level len top C Arm P T
(Keep (strlit "node") _ ltac:(discriminate) ltac:(discriminate) Nd) Seg Sl
(Keep (strlit "key") _ ltac:(discriminate) ltac:(discriminate) K)(Keep (strlit "level") _ ltac:(discriminate) ltac:(discriminate) Lv)
(Keep (strlit "klen") _ ltac:(discriminate) ltac:(discriminate) Len) (Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top) E)as[(R & Post & Tab & Loc)|(Fit & u & z & A & Post & Tab & N & Cursor & Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top)]]]].
- right;exists u,z;auto 10.
Qed.
End Qza0f.

Module Qza10.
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
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qza0d Qz9cc.
Import Qza0e Qza0f.
Theorem extension_delete_row_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->has_word s(strlit "top")top ->
split_path_pool s h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(erase_step,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct(normal_delete_row_dispatch start s t node C At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(reached_extension_delete_dispatch start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R & P & T & Off & End)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(leave_word pre z (strlit "k")(strlit "res") node ltac:(discriminate) R)|].
split;[exact P|split;[exact T|split;[exact(leave_word pre z (strlit "k")(strlit "go")(n2w 0) ltac:(discriminate) Off)|exact(leave_word pre z (strlit "k")(strlit "top")top ltac:(discriminate) End)]]].
- destruct(dispatch_trace s u node Cs N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node))) u node Cs (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End Qza10.

Module Qza11.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qz9cb Qza10.
Definition matched_extension_push {F}{origin:prog 64}(start:state 64 F) h hp live kinds hdr node key level len:=
exists u z,reached origin start(allocating_push true)u /\split_path_pool u h hp live kinds /\
sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u (n2w 0) key level len /\evaluate(allocating_push true,u)=(None,z).
Theorem extension_root_descent {F}{origin:prog 64}(start s mid:state 64 F) h hp live kinds node hdr key level len:
code start=guest_table ->reached origin start(While descent_guard erase_step)(delete_start s) ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
(has_word mid(strlit "res")node /\split_path_pool mid h hp live kinds /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0))) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in *.
assert(Top:has_word entry top_key(n2w 0))by reflexivity.
assert(Args:has_word(dec_clock entry)(strlit "node")node /\has_word(dec_clock entry)(strlit "key")key /\has_word(dec_clock entry)(strlit "level")level /\has_word(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd & Ky & Lvl & Ln).
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn [bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(erase_step,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate) B))as Site.
destruct(extension_delete_row_cases start (dec_clock entry) u h hp live kinds hdr node key level len (n2w 0) C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R & P & T & Off & Stack)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
+ rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;left;split;[exact R|split;[exact P|split;[exact T|cbn[stack_guard run_guard eval];rewrite Stack;reflexivity]]].
+ right;split;[exact Fit|exists x,y;auto 8].
Qed.
End Qza11.

Module Qza12.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qza10.
Import Qz6e3 Qza11.
Theorem extension_root_delete_body {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start(function_body guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(extension_root_descent start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res & P & T & Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn [evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End Qza12.

Module Qza13.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qz7ab Qz6e3 Qza12 Qza11.
Lemma handled_call_clock {F} kind f args (s t:state 64 F):
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p [ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem extension_root_delete_wrapper {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start delete_wrapper s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\path_returned_root t h node /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(path_code _ _ Cstart _ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(handled_call_clock _ _ _ caller _ Try)]]]. }
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:has_word caller(strlit "key")key /\has_word caller(strlit "klen")len /\has_word caller(strlit "level")level).
{ unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:has_word entry(strlit "key")key /\has_word entry(strlit "level")level /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).
destruct(extension_root_delete_body start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> & P & Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")node) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res Return) as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
assert(Own:path_returned_root done_ h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Own.
- change(sponge_block_table u hdr).
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End Qza13.

Module Qza14.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qz973 Qza13 Qza11 Qz9fc.
Definition indexed_extension_push {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\live node /\kinds node=extension_block /\matched_extension_push (origin:=setter_delete) s h hp live kinds hdr node key (n2w 0) len.
Theorem delete_extension_setter_cases {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_push s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;
destruct(encoded_index_buffer s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached setter_delete s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
cbn [OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
destruct(extension_root_delete_wrapper s entry z h hp live kinds node hdr key (n2w 0) len v (path_code _ _ (proj1 M) _ _ At) Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> & Ready & T)|(Fit & Push)].
- left;split;[|exact T];eapply(path_result_at_writeback _ h node);[| |exact Ready];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End Qza14.

Module Qza15.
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
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz35b.
Import Qz91b Qz4e.
Import Qz92b Qz916.
Import Qz92c Qz68.
Definition extension_record_words (q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(delete_ext_writes parent node seg len) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(delete_ext_writes parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem allocated_extension_record_words {F}(s t:state 64 F) fp sp parent node seg len:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
evaluate(allocating_push true,s)=(None,t) ->exists q,
has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(extension_record_words q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(ext_push_effect entry u q parent node seg len Q (Other top_key parent ltac:(discriminate) Top) (Other (strlit "node") node ltac:(discriminate) N) (Other (strlit "seg") seg ltac:(discriminate) S) (Other (strlit "sl") len ltac:(discriminate) L) Fill)as(G & New & Par & Stores).
exists q;split;[apply leave_word;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;rewrite read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qza15.

Module Qza16.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Definition installed_extension_record {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,
has_word u top_key parent /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\has_word z top_key q /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q /\w2n q+40<=w2n sp /\
holds(extension_record_words q parent node seg sl)(memory z) /\
(forall lvl,has_word u(strlit "level")lvl ->has_word z(strlit "level")(lvl+sl)%w).
Definition indexed_extension_child {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds u z child,
FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\
reached setter_delete s(allocating_push true)u /\evaluate(allocating_push true,u)=(None,z) /\
has_word u(strlit "node")node /\live node /\kinds node=extension_block /\
child=theWord(memory u(node+n2w 48)%w) /\has_word z(strlit "node")child /\live_child live child /\
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
(forall k l,split_buffer u h hp live kinds k l ->split_buffer z h hp live kinds k l) /\installed_extension_record u z hp node /\push_cursor u (n2w 0) key (n2w 0) len.
Theorem timed_indexed_extension_child {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start setter_delete s ->w2n hdr<=w2n h ->
evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->indexed_extension_push s h hdr node ->indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved Site Low E End (k & l & hp & live & kinds & Pair & Fit & In & Kind & u & z & At & Pool & Table & N & Cursor & Run).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Reach.
pose proof(reached_exit_clock _ _ _ _ At)as Bound;rewrite E in Bound;cbn [snd]in Bound.
pose proof(delete_push_arena_observer start u (allocating_push true) lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(extension_push_arena_frame start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post & T & Keep).
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & BoundHP & Floor & Order & _).
destruct Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M Reach)as(parent & Top).
destruct(reached_ext_push_fields start u node (proj1 M) Reach N)as(_ & seg & sl & S & L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room.
pose proof(allocated_ext_selects_child u z node seg sl parent sp fp (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L ltac:(lia) Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(allocated_extension_record_words u z fp sp parent node seg sl (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L Run)as(q & TopZ & Gz & Lo & Hi & Words).
assert(Rec:installed_extension_record u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(ext_push_level u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem timed_extension_delete_setter {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start setter_delete s ->has_word s(strlit "m")h ->has_word s(strlit "root")node ->
encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->
(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(delete_extension_setter_cases start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(timed_indexed_extension_child start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End Qza16.

Module Qza17.
Import Qz9c4.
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
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97e Qz97d.
Import Qz9b5 Qz9bb.
Import Qz8f3 Qza00.
Theorem framed_matched_leaf_table (track:bool) {F}(s t:state 64 F) hdr h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\path_returned_root t h n /\(index_table_frame track) t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(matched_leaf_path_root s t h n ptr len ret C Own Nz Tag Nd P L E)as(R & After).
split;[exact R|split;[exact After|]].
destruct Own as(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E)as(_ & G & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qza17.

Module Qza18.
Import Qz9c4.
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
Import Qz9c3 Qz9ca Qz8f3.
Theorem framed_leaf_path_prefix_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Low Table E.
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
assert(Tz:(index_table_frame track) after hdr).
{ apply((transport_index_table_frame track) s after hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals z=globals s);reflexivity|exact D|intros a _ _;change(memory z a=memory s a);rewrite(f_equal fst Obs:memory z=memory s);reflexivity]. }
apply((framed_leaf_split_binding_table track) start after u h hp live kinds ek el rk rl pl ptr size ret hdr M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qza18.

Module Qza19.
Import Qz9c4.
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
Import Qza17 Qza18 Qz8f3.
Theorem framed_insert_stored_leaf_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Low Table E.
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
- injection Run as -> <-;assert(Own:path_returned_root en h node) by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
exact(proj2(proj2((framed_matched_leaf_table track) en mid hdr h node ptr size ret C Own Nz Tag Nd P Ln Low Table Probe))).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Tm:(index_table_frame track) mid hdr).
{ apply((transport_index_table_frame track) en mid hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact D|intros addr _ _;rewrite Mem;reflexivity]. }
apply((framed_leaf_path_prefix_table track) start mid z h hp live kinds ek el rk rl ptr size ret hdr M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End Qza19.

Module Qza1a.
Import Qz9c4.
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
Import Qza19 Qza07 Qz8f3 Qza03.
Lemma framed_assign_stored_leaf_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size hdr:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(call,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Low Table E.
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
exact((framed_insert_stored_leaf_table track) start en z h hp live kinds node rk rl ptr size v hdr M B Site Pool In Kind Nz Buf Nd K Ln P Sz Low Table Run).
Qed.


Theorem framed_stored_leaf_dispatch_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Low Table E;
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
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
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
exact((framed_assign_stored_leaf_table track) start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size hdr M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Low Tu Choice).
Qed.
Definition stored_leaf_dispatch_table {F} := @framed_stored_leaf_dispatch_table true F.
End Qza1a.

Module Qza1b.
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
Import Qza03 Qz9e1 Qz2d9 Qz5f3 Qz38c Qz4d Qz389.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz997.
Import Qza1a Qz8f3 Qz9ec.
Theorem stored_leaf_root_row_table {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->table_null_row_result t hdr.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) Low Table E.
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
pose proof(stored_leaf_dispatch_table start en last h hp live kinds node key len level ptr size hdr M B ChoSite Pool In Kind Nz Nd Buf Keys Low Table Choice)as Tab.
destruct(stored_leaf_dispatch start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice) as(r & R & Ready & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
destruct(table_null_relink last _ hdr r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Tab (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.
End Qza1b.

Module Qza1c.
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
Import Qza1b Qz9ec Qz8f3.
Lemma one_stored_leaf_table_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->table_null_row_result t hdr.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Low Table E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_leaf_root_row_table start (dec_clock s) u h hp live kinds node key len level ptr size hdr M B Site Nd Slot Pool In Kind Nz Buf Keys Low Table Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem stored_leaf_root_insertion_table {F}(start s t:state 64 F) h hp live kinds node key len level ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
sponge_block_table t hdr.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Low Table Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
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
destruct(one_stored_leaf_table_row start entry u h hp live kinds node key len level ptr size hdr M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Low Table Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exact Ready.
Qed.
End Qza1c.

Module Qza1d.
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
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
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
Import Qza1c Qz8f3.
Theorem insert_leaf_table_update {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(insert_set_call,s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M B At H Old Own Cell Nz Tag Floor Table E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block) by(pose proof(proj1(Graph node In)) as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
exact(stored_leaf_root_insertion_table start entry z h hp live kinds node key len (n2w 0) ptr size v hdr M B Visit N Pool In Kind Nz Buf0 Keys Floor Table Run).
Qed.
End Qza1d.

Module Qza1e.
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
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Import Qz976 Qz97a Qz974.
Import Qz9b1 Qz9ab Qz9ac.
Import Qz9f4 Qz9f3 Qz9f0 Qz9ef Qz9ea Qz8f3 Qz3ab.
Import Qz9e4.
Import Qz921 Qz9da Qz9fc Qz973 Qz9b4 Qza06 Qz9b3 Qz9b5 Qz97b.
Import Qza08 Qz9f5 Qz9ff.
Import Qza09 Qza16 Qza1d Qz5d5.
Definition timed_internal_updates {F}(start:state 64 F) h hdr lower:=forall del s t old,
let p:=if del:bool then setter_delete else insert_set_call in
reached Qz1e.entry_call start p s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->encoded_index_paths s h ->
((theWord(memory s old)=n2w 2 /\(del=false \/indexed_extension_child s h hdr old)) \/theWord(memory s old)=n2w 3) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->evaluate(p,s)=(None,t) ->lower<=clock t ->
path_replacement t h /\sponge_block_table t hdr.
Theorem timed_indexed_update_arm {F}(start s t:state 64 F) h hdr old lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
timed_internal_updates start h hdr lower ->
reached Qz1e.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
memory s h=Word old ->encoded_index_paths s h ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->lower<=clock t ->path_replacement t h /\sponge_block_table t hdr.
Proof.
intros M B Low Prior Saved Remaining Site H Root Cell Forest Floor Table E Time.
destruct(decide(old=n2w 0))as[->|Nz].
{ split;[exact(empty_path_arm start s t h M B Site H Root Forest E)|].
destruct(empty_root_arm_table start s t hdr M B Site Root Floor Table E)as(r & R & T);exact T. }
assert(Cases:forall del,reached Qz1e.entry_call start(if del:bool then setter_delete else insert_set_call)s ->
evaluate((if del then setter_delete else insert_set_call),s)=(None,t) ->path_replacement t h /\sponge_block_table t hdr).
{ intros del At Run;destruct(decide(theWord(memory s old)=n2w 1))as[Leaf|Other].
- destruct del;split.
+ exact(path_delete_leaf_update start s t h old M B At H Root Forest Cell Nz Leaf Run).
+ exact(delete_leaf_table_update start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
+ exact(path_insert_leaf_update start s t h old M B At H Root Forest Cell Nz Leaf Run).
+ exact(insert_leaf_table_update start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
- assert(Internal:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ assert(NH:theWord(memory s old)<>n2w 0)by(destruct del;[exact(normal_delete_setter_tag start s t old M B At Root Nz Run)|exact(normal_insert_setter_tag start s t old M B At Root Nz Run)]).
destruct(encoded_index_buffer s h Forest)as(key & len & _ & hp & out & dst & root & sec & live & kinds & (_ & _ & _ & _ & _ & _ & _ & (R & _) & _ & Tags & Valid & _) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Zero|In];[contradiction|].
pose proof(proj1(Tags old In))as K;destruct(kinds old);[exfalso;apply NH|exfalso;apply Other|left|right];exact K. }
destruct Internal as[Ext|Br].
+ destruct del.
* destruct(timed_extension_delete_setter start s t h hdr old lower M B Prior Saved At H Root Forest Cell Nz Ext Low Table Run Time)as[Done|Push];[exact Done|].
exact(Remaining true s t old At H Root Nz Cell Forest (or_introl(conj Ext(or_intror Push))) Floor Table Run Time).
* exact(Remaining false s t old At H Root Nz Cell Forest (or_introl(conj Ext(or_introl eq_refl))) Floor Table Run Time).
+ exact(Remaining del s t old At H Root Nz Cell Forest (or_intror Br) Floor Table Run Time). }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in * end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached Qz1e.entry_call start(If guard setter_delete insert_set_call)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G))as At.
destruct(negb _)eqn:Side;[exact(Cases true At E)|exact(Cases false At E)].
Qed.
End Qza1e.

Module Qza1f.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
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
Theorem timed_published_setter {F}(start s t:state 64 F) h hdr ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start setter_body s ->
has_word s(strlit "m")h ->indexed_path_graph s h ->w2n hdr<=w2n h ->hash_before_block s ->
sponge_block_table s hdr ->timed_internal_updates start h hdr lower ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr /\indexed_path_graph t h.
Proof.
intros M B Prior Saved At H Own Below Order Table Writes E Time;destruct(returning_binding_route _ _ _ _ _ _ _ _ E) as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge) as(Hm & Data).
destruct(reached_setter_conversion start s M B At)as(hp & n & P & Cap & _).
assert(Credit:allocated_through(w2n hdr)(globals s)).
{ destruct Own as(p & out & dst & root & sec & live & kinds & Ptr & _ & _ & Room & _);rewrite P in Ptr;injection Ptr as <-;exists hp;split;[exact P|lia]. }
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
{ destruct Data as(hpv & out & dst & root & sec & live & kinds & key & len & Graph & Pair & More).
exists hpv,out,dst,root,sec,live,kinds,key,len;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct(timed_indexed_update_arm start _ before h hdr old lower M B Below Prior Saved Writes Site HH RR Cell Data' Floor T Step Bound)as(Ready & Keep).
split;[|exact(path_store_result before end_ h ret Ready Store)].
destruct Ready as(r & Hafter & Rafter & _);exact(indexed_root_store_table before end_ hdr h r ret Hafter Rafter Below Keep Store).
Qed.
End Qza1f.

Module Qza20.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz9e9 Qz957 Qz9e8 Qz8f3 Qz2ac Qz23 Qz1e Qz3ab Qz450 Qz924 Qz966.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9f0 Qz890 Qz8f Qz2d8 Qz173.
Import Qz9f5 Qz9f3 Qz9e7 Qz9b1 Qz9b5 Qz978 Qz1c Qz64.
Local Opaque guestAst guest_table evaluate.
Import Qza1f Qza1e Qz5d5 Qz9f6.
Theorem timed_index_row_return input ctxt s0 k row t hdr h i lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->timed_internal_updates start h hdr lower ->reached Qz1e.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->w2n hdr<=w2n h ->indexed_path_graph row h ->
sponge_block_table row hdr ->evaluate(trie_row,row)=(None,t) ->lower<=clock t ->indexed_path_graph t h /\sponge_block_table t hdr /\has_word t(strlit "m")h.
Proof.
intros D start Prior Saved Writes Seen Hr Ix Low Graph Tr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(EndH:has_word t(strlit "m")h)by(unfold has_word;rewrite(framed_sound (strlit "m")trie_row eq_refl _ _ _ Run Logic.I);exact Hr).
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
pose proof(block_table_at_row_setter input ctxt s0 k row st hdr i D Seen Ix Tr Path)as T.
pose proof(indexed_setter_hash_order input ctxt s0 k row st i D Seen Ix Path)as Order.
destruct(paths_at_set_call start row st h i M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz81.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1e.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
destruct(timed_published_setter start _ mid h hdr v lower M Base Prior Saved Visit Hin Owned Low Order T Writes Call Time)as(Keep & Next).
exact(conj Next(conj Keep EndH)).
Qed.
End Qza20.

Module Qza21.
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
Theorem timed_index_loop input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->timed_internal_updates start h hdr lower ->w2n hdr<=w2n h ->
reached Qz1e.entry_call start index_loop head ->table_and_tree head hdr h ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->table_and_tree t hdr h.
Proof.
intros D start Prior Saved Writes Low Site Initial Run Time.
assert(All:forall n s,clock s=n ->reached index_loop head index_loop s ->table_and_tree s hdr h ->
evaluate(index_loop,s)=(None,t) ->table_and_tree t hdr h).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Inv E.
change(evaluate(While (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Inv].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached index_loop head trie_row(dec_clock s))by(eapply reached_child;[exact Path|eapply while_body_run;[exact G|exact Nz|exact Tick]]).
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- assert(Ix:exists i,has_word s(strlit "i")i).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:I;try discriminate G;exists i;exact I. }
destruct Ix as(i & Iv).
destruct Inv as(Graph & T & Hm).
pose proof(evaluate_clock _ _ _ _ E)as RowEnd.
pose proof(timed_index_row_return input ctxt s0 k (dec_clock s) u hdr h i lower D Prior Saved Writes (reached_trans _ _ _ _ _ _ Site Row) Hm Iv Low Graph T B ltac:(lia))as Kept.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
refine(IH(clock u) ltac:(lia) u eq_refl _ Kept E).
exact(reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))). }
exact(All _ head eq_refl (reached_root _ _) Initial Run).
Qed.
End Qza21.

Module Qza22.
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
Import lemmas.
Import Qz1c Qz35c Qz35b Qz40 Qz42 Qz64 Qz51 Qz26 Qz1 Qz91d.
Lemma finished_push_active {F} ext(s t:state 64 F):
evaluate(allocating_push ext,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intros E;destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & _ & _ & _ & Run & ->).
apply leave_word;[destruct ext;discriminate|].
destruct ext;cbv [deletion_push_body push_key]in Run;
repeat (let mid:=fresh "mid" in let Tail:=fresh "Tail" in destruct(seq_done _ _ _ _ Run)as(mid & _ & Tail);clear Run;rename Tail into Run).
all:destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qza22.

Module Qza23.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Import Qz3b8 Qz42.
Import Qz4f9.
Import Qz35c Qze3 Qzb3 Qz93f Qz7e Qz943 Qz941 Qz91d Qz946 Qz964 Qz35b Qz40 Qz921.
Lemma scoped_sole_parent {F} origin mark parent(start initial s:state 64 F) q:
sole_parent mark parent ->code start=guest_table ->reached Qz1e.entry_call start origin initial ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)origin=true ->mark origin=false ->
reached origin initial q s ->mark q=true ->
exists x,reached origin initial parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & _ & _) C Begin Good Off At M.
destruct(reached_incoming mark _ _ D P origin initial s q (path_code _ _ C _ _ Begin) Good Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Begin R) Matched)as Member.
rewrite Only in Member;destruct Member as[<-|[]];exists x;auto.
Qed.
Fixpoint scoped_route_check origin ds mark:=match ds with []=>true|_::tail=>
let m:=path_mark tail mark in negb(m origin) &&excludes_site(disallowed_parent m(immediate_mark m))(fun _=>true)origin &&scoped_route_check origin tail mark end.
End Qza23.

Module Qza24.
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
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Import Qz3b8 Qz42.
Import Qz4f9.
Import Qzb3 Qz35c Qz941 Qz91d Qz946 Qz964 Qz35b Qz40.
Definition extension_temporaries:=List.map strlit ["k";"seg";"sl";"pl"].
Definition after_extension_push {F}(z t:state 64 F):=t=set_locals(locals t)z /\
forall k,~List.In k extension_temporaries ->FLOOKUP(locals t)k=FLOOKUP(locals z)k.
Lemma after_push_self {F}(z:state 64 F):after_extension_push z z.
Proof. split;[destruct z;reflexivity|reflexivity]. Qed.
Lemma after_push_leave {F}(s z t:state 64 F) k:List.In k extension_temporaries ->after_extension_push z t ->after_extension_push z(leave_local s t k).
Proof.
intros Member (State & Loc);split.
- rewrite State at 1;reflexivity.
- intros key Away;rewrite <-Loc by exact Away;unfold leave_local;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)k);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _)as[Eq|];[subst;contradiction|reflexivity|subst;contradiction|reflexivity].
Qed.
End Qza24.

Module Qza25.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz922 Qz6f8 Qz8ad.
Import Qz35c.
Import Qz93f.
Definition delete_concat_observer(p:prog 64):bool:=erase_loop_marker p ||
match p with DecCall k _ f _ (Seq (panLang.Call _ g _) _) =>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(g=strlit "memcpy")|_=>false end.
Example delete_concat_sites:delete_concat_observer erase_loop=true /\delete_concat_observer(function_body guestFn_nibbles_concat)=true.
Proof. split;reflexivity. Qed.
Example delete_concat_excludes_writers:forallb(excluded_entry delete_concat_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_concat_excludes_initializers:forallb(excluded_entry delete_concat_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_concat_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->saved_pair_words Qz1e.entry_call s lower ->
delete_concat_observer p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena delete_concat_observer s u p lower delete_concat_excludes_writers delete_concat_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qza25.

Module Qza26.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz53c Qz911 Qz913 Qz535 Qz4a.
Open Scope N_scope.
Lemma copy_keeps_nibble {F}(s t:state 64 F) dst src n a:
copy_prefix s t dst src n ->(forall i,i<n ->a<>byte_offset dst i) ->
small_byte_at s a ->small_byte_at t a.
Proof. intros(_ & Keep) Away (v & Read & Bound);exists v;rewrite(Keep a Away);auto. Qed.
Lemma copied_nibble_prefix {F}(s t:state 64 F) dst src n:
copy_prefix s t dst src n ->nibble_prefix s src n ->nibble_prefix t dst n.
Proof.
intros(Reads & _) Source i B;destruct(Source i B)as(v & R & Small);exists v;split;[exact(eq_trans(Reads i B)R)|exact Small].
Qed.
Theorem concatenated_nibble_copies {F}(s u t:state 64 F) dst a b al bl:
w2n dst+al+bl<=dimword 64 ->(bl=0 \/w2n b+bl<=w2n dst) ->
nibble_prefix s a al ->nibble_prefix s b bl ->
copy_prefix s u dst a al ->copy_prefix u t(byte_offset dst al)b bl ->
nibble_prefix t dst(al+bl).
Proof.
intros Cap Below Left Right First Second.
pose proof(copied_nibble_prefix s u dst a al First Left)as Prefix.
assert(Suffix:nibble_prefix u b bl).
{ intros j B;apply(copy_keeps_nibble s u dst a al _ First);[|exact(Right j B)].
intros i I Eq;apply(f_equal w2n)in Eq;change(w2n(byte_offset b j)=w2n(byte_offset dst i))in Eq.
destruct Below as[->|L];[lia|];rewrite !byte_offset_value in Eq by(pose proof(w2n_lt dst);lia);lia. }
pose proof(copied_nibble_prefix u t(byte_offset dst al)b bl Second Suffix)as Copied.
intros j J;destruct(N.lt_ge_cases j al)as[Prior|Later].
- apply(copy_keeps_nibble u t(byte_offset dst al)b bl _ Second);[|exact(Prefix j Prior)].
intros i I Eq;assert(A:w2n dst+al<dimword 64)by lia.
apply(f_equal w2n)in Eq;change(w2n(byte_offset dst j)=w2n(byte_offset(byte_offset dst al)i))in Eq.
rewrite (byte_offset_value dst j) in Eq by lia.
rewrite byte_offset_value in Eq by(rewrite byte_offset_value by lia;lia).
rewrite byte_offset_value in Eq by lia;lia.
- specialize(Copied(j-al)ltac:(lia)).
replace(dst+n2w j)%w with(byte_offset dst al+n2w(j-al))%w;[exact Copied|].
unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;replace(al+(j-al))with j by lia;reflexivity.
Qed.
End Qza26.

Module Qza27.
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
Import Qz35d Qz581 Qza26 Qz53c Qz535 Qz913 Qz911 Qz916.
Lemma followed_nibble_copy {F} dst src len tail(s t:state 64 F) v out ptr n:
code s=guest_table ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s /\code u=guest_table /\copy_prefix s u out ptr n /\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(seq_return_after _ _ _ _ _ ltac:(intros a b w R;exact(falls_through_sound(copy_call dst src len)eq_refl _ _ _ R)) E)as(u & Copy & Run).
exists u;split;[exact(proj1(copy_call_range s u dst src len out n C D N Fit DR Copy))|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)|split;[exact(copy_call_contents s u dst src len out ptr n C D S N Fit DR SR Sep Copy)|exact Run]]].
Qed.
Theorem concat_nibble_contents {F}(s t:state 64 F) hp fp sp a b al bl v:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")(n2w al) ->has_word s(strlit "bl")(n2w bl) ->
(al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->
nibble_prefix s a al ->nibble_prefix s b bl ->al+bl+32<dimword 64 ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
v=ValWord hp /\nibble_slice t hp(n2w(al+bl))(w2n(heap_next hp(n2w(al+bl)))).
Proof.
intros C P O PA PB A B Left Right NA NB Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & ptr & allocated & last & Args & L & Run & Copies & ->).
change(extra.OPT_MMAP (eval s) [add_locals "al" "bl"]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite(add_locals_eval _ _ _ _ _ A B),word_add_n2w in Args;injection Args as <-.
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) allocated hp fp sp ptr C P O L Run)
as (-> & Room & Pt & Ot & Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var (strlit "out") (ValWord hp) (set_locals (locals s) allocated)) in *.
assert(H:has_word entry (strlit "out") hp /\ has_word entry (strlit "al") (n2w al) /\ has_word entry (strlit "bl") (n2w bl))
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as (HP & Al & Bl).
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C).
pose proof(w2n_lt (heap_next hp (n2w(al+bl)))) as Max.

assert(Ap:has_word entry(strlit "a")a /\has_word entry(strlit "b")b)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ap as(Aptr & Bptr).
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->
w2n ptr+n<=dimword 64 /\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase [->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra & Sa).
destruct(followed_nibble_copy(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia) ltac:(lia) Ra Sa Copies)as(mid & L1 & C1 & First & Tail).
assert(Hm:has_word mid(strlit "out")hp /\has_word mid(strlit "al")(n2w al) /\has_word mid(strlit "bl")(n2w bl) /\has_word mid(strlit "b")b)by(unfold has_word;rewrite L1;auto).
destruct Hm as(Hp1 & Al1 & Bl1 & Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply frame_slot_offset;lia).
destruct(SeparatedRanges b bl (hp+n2w al)%w ltac:(lia) Right)as(Rb & Sb).
destruct(followed_nibble_copy(add_locals "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1 (add_locals_eval _ _ _ _ _ Hp1 Al1) Bp Bl1 ltac:(lia) ltac:(lia) Rb Sb Tail)as(done0 & L2 & C2 & Second & Ret).
assert(Hd:has_word done0(strlit "out")hp)by(unfold has_word;rewrite L2;exact Hp1).
destruct(returned_cached_local done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(Carry:forall ptr n,nibble_prefix s ptr n ->nibble_prefix entry ptr n).
{ unfold entry,nibble_prefix,small_byte_at,loaded_byte;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia;split;[exact Room|]].
exact(concatenated_nibble_copies entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
End Qza27.

Module Qza28.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import byte alignment.
Import Qz9b2 Qz97a Qza27 Qz35d Qz9d Qz916.
Lemma split_pool_fresh_bytes {F}(s t:state 64 F) h hp next live kinds p res:
split_path_pool s h hp live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
evaluate(p,s)=(res,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) ->
(forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->split_path_pool t h next live kinds.
Proof.
intros(out & dst & sec & Hp & O & D & Room & Low & Idx & Above & Cell & Blocks & Graph & Paths & Keys) Al Grow Run H G Mem.
destruct(frame_existing_path_region s t(w2n h+16)hp(w2n next)kinds live p res Al Grow Blocks Above Paths Keys Run ltac:(auto))as(New & High).
destruct(indexed_graph_key_footprint hp kinds live out Blocks ltac:(intros n In;specialize(Above n In);lia))as(Foot & _).
exists out,dst,sec;split;[exact H|split;[rewrite G by(cbn;tauto);exact O|split;[rewrite G by(cbn;tauto);exact D|split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[rewrite Mem;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
destruct Blocks as(Fit & Apart);split;[split;[intros n In;specialize(Fit n In);lia|exact Apart]|].
split;[exact(frame_below _ hp _ _ Mem Foot Graph)|exact(conj New High)].
Qed.
Lemma newly_allocated_split_buffer {F}(t:state 64 F)h hp next live kinds len:
w2n h+16<=w2n hp ->aligned 3 hp ->trie_blocks(w2n hp)live kinds ->
nibble_slice t hp len(w2n next) ->split_buffer t h next live kinds hp len.
Proof.
intros Low Al Blocks Slice;split.
- apply(allocated_graph_key t(w2n hp)(w2n next)live kinds hp len (N.le_refl _)Al(w2n_lt next)Blocks Slice).
- intros a(j & B & ->);unfold byte_align;rewrite w2n_align.
change(w2n h+16<=w2n(hp+n2w j)%w/8*8).
destruct Slice as(Fit & _);rewrite frame_slot_offset by(pose proof(w2n_lt next);lia).
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;lia.
Qed.
End Qza28.

Module Qza29.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz2b5 Qza28 Qza27 Qz35d Qz9d ProtectedGlobal.
Lemma separated_nibble_data {F}(s:state 64 F) h hp live kinds k l:
split_buffer s h hp live kinds k l ->
(w2n l=0 \/w2n k+w2n l<=w2n hp) /\nibble_prefix s k(w2n l).
Proof. intros(([->|(Fit & Bytes)] & _) & _);[split;[left;reflexivity|intros j J;change(j<0)in J;lia]|auto]. Qed.
Theorem concat_separated_paths {F}(s t:state 64 F) h hp fp sp live kinds hdr a b al bl v:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
v=ValWord hp /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp len /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low A B Ap Bp Al Bl Run.
destruct(separated_nibble_data s h hp live kinds a al A)as(LA & NA).
destruct(separated_nibble_data s h hp live kinds b bl B)as(LB & NB).
assert(Fit:w2n al+w2n bl+32<dimword 64).
{ destruct O as(_ & Cap & _);unfold scratchStart in Cap;
change(dimword 64)with 18446744073709551616;destruct LA,LB;lia. }
assert(Aw:has_word s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact Al).
assert(Bw:has_word s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Bl).
destruct(concat_nibble_contents s t hp fp sp a b(w2n al)(w2n bl)v C P O Ap Bp Aw Bw LA LB NA NB Fit Run)as(Val & Slice).
destruct(concat_frame s t hp fp sp (w2n al)(w2n bl)v C P O Aw Bw Fit Run)as(_ & Pt & Ot & Room & Changed).
pose proof Pool as(out & dst & sec & _ & _ & _ & Hroom & _ & _ & _ & _ & Blocks & _).
destruct O as(_ & _ & _ & _ & _ & Align & _).
assert(G:forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s t _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
split;[exact Val|split;[exact Pt|split;[exact Ot|split]]].
- apply(split_pool_fresh_bytes s t h hp (heap_next hp(n2w(w2n al+w2n bl))) live kinds _ _ Pool Align ltac:(lia)Run (proj1 Pt));[intros k [<-|[<-|[]]];apply G;cbn;tauto|intros;apply Changed;left;assumption].
- split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Changed;left;lia]|split].
+ exact(newly_allocated_split_buffer t h hp _ live kinds _ Hroom Align Blocks Slice).
+ split;[|intros;apply Changed;left;assumption]. intros addr Above;apply Changed;right;destruct Ot as(_ & Limit & Fp & _);lia.
Qed.
End Qza29.

Module Qza2a.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza25 Qza29.
Theorem installed_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(function_body guestFn_nibbles_concat)s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
v=ValWord hp /\split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp len /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(delete_concat_arenas start s _ lower M B Prior Saved (proj2 delete_concat_sites)At ltac:(lia))as(base & fp & sp & Pointers & Order).
pose proof P as(out & dst & sec & H & _);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as <-.
destruct(concat_separated_paths s t h hp fp sp live kinds hdr a b al bl v(path_code _ _(proj1 M)_ _ At)Pointers Order P T Low A D Pa Pb La Lb Run)
as(V & _ & _ & Pool & Table & Buf & Keep).
exact(conj V(conj Pool(conj Table(conj Buf Keep)))).
Qed.
End Qza2a.

Module Qza2b.
Import Qz9c4.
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
Import Qz9bf Qz997 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz996 Qz34a Qz995 Qz361 Qz389.
Import Qz9ba Qz9eb.
Theorem framed_returning_leaf_constructor (track:bool) {F}(start s t:state 64 F) h hp live kinds hdr nib len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\(index_table_frame track) t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table K L V S Run.
destruct(split_allocated_leaf start s t h hp live kinds nib len ptr size ret M B Site Pool Buf K L V S Run)as(R & P & _).
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl Site)as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(leaf_fresh s t hp ret(path_code _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_ & Size & Limit & G & Mem).
split;[exact R|split].
- apply pool_returned_root;do 3 eexists;split;[exact P|right;right;reflexivity].
- split;[apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|].
intros addr Bound;apply Mem;right;change(w2n(heap_next hp(n2w 64))<=scratchStart)in Limit;lia.
Qed.
Definition returning_leaf_constructor {F} := @framed_returning_leaf_constructor true F.
End Qza2b.

Module Qza2c.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz995 Qza2b Qz361.
Theorem tail_returning_leaf {F}(start s t:state 64 F) h hp live kinds hdr x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args p M B At Pool Buf Low Table X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Args:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")sizew).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N & Len & Ptr & Size).
destruct(returning_leaf_constructor start entry u h hp live kinds hdr nib len ptr sizew ret M B Site Pool Buf Low Table N Len Ptr Size Run)as(R & P & T & Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End Qza2c.

Module Qza2d.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz35d Qz360 Qza2c Qz6e3 Qz312.
Definition after_concat:=match concat_finish with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma concat_child_length {F}(s:state 64 F) child len:has_word s(strlit "nc")child ->
memaddrs s(child+n2w 40)%w ->memory s(child+n2w 40)%w=panSem.Word len ->eval s child_len=Some(ValWord len).
Proof.
intros N Domain Cell;unfold child_len;cbn[eval];rewrite(increment_eval s _ _ _ N);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(child+n2w 40)%w))=Some(ValWord len));rewrite Cell;reflexivity|contradiction].
Qed.
Theorem leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->has_word s(strlit "ck")(n2w 1) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 1))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:has_word en(strlit "cat")cat)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:has_word en(strlit "cl")(al+bl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _ [?x;?y;?p;?n],_)=_=>exact(tail_returning_leaf start en last h hp live kinds hdr x y p n cat(al+bl)%w ret M B Called Pool Buf Low Table Ptr Ln Choose)end.
Qed.
End Qza2d.

Module Qza2e.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.


Lemma pool_stored_buffer {F}(s:state 64 F) h hp live kinds node key len:
split_path_pool s h hp live kinds ->live node ->path_block(kinds node) ->
memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->
split_buffer s h hp live kinds key len.
Proof.
intros(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Paths & Above) In Kind Ptr Len.
destruct(Paths node In Kind)as(p & l & P & L & Slice & Disjoint).
rewrite Ptr in P;injection P as <-;rewrite Len in L;injection L as <-.
split;[exact(conj Slice Disjoint)|exact(Above node In Kind key len Ptr Len)].
Qed.
End Qza2e.

Module Qza2f.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza2a Qza2d Qz35d Qz360 Qz1d0 Qz312 Qza2e.
Theorem leaf_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->kinds child=leaf_block ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 1) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In (or_introl Kind) Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(n2w 1) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
destruct(leaf_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(V & Own & T & Final).
exists(heap_next hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End Qza2f.

Module Qza30.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qzd4 Qza2f Qz35d Qz360 Qz35e Qz6e3 Qz1d0.
Lemma reached_skipped_guard {F}root(start s:state 64 F)g yes tail:
reached root start(Seq(If g yes panLang.Skip)tail)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start tail s.
Proof. intros At G;eapply reached_child;[exact At|apply seq_right_run;rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity]. Qed.
Theorem surviving_leaf_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:gas_cell s child 0=panSem.Word(n2w 1)).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(n2w 1)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 1))s)in *.
assert(Fields:has_word en(strlit "ck")(n2w 1) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(leaf_concat_arm start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qza30.

Module Qza31.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz367 Qz891 Qza30 Qz35d.

Import Qz389 Qz366 Qz9a Qz4d.
Lemma scoped_optional_exit {F}root(start s t:state 64 F)g p q v:
reached root start(Seq(If g p panLang.Skip)q)s ->exits_or_tail p=true ->
evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->
(reached root start p s /\evaluate(p,s)=(Some(panSem.Return v),t)) \/
(reached root start q s /\evaluate(q,s)=(Some(panSem.Return v),t)).
Proof.
intros At End E;pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
destruct(negb _)eqn:On.
- destruct(evaluate(p,s))as[[r|]last]eqn:R;[injection E as -> ->;left;auto|exfalso;exact(exits_or_tail_sound p End s last R)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;split;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord];rewrite On,evaluate_eqn;reflexivity]|exact E].
Qed.
Theorem cleared_collapse_cases {F}root(start s t:state 64 F) node v:
code s=guest_table ->reached root start collapse_cases s ->has_word s(strlit "vl")(n2w 0) ->has_word s(strlit "node")node ->
evaluate(collapse_cases,s)=(Some(panSem.Return v),t) ->
(v=ValWord node /\t=empty_locals s) \/ (reached root start collapse_one s /\evaluate(collapse_one,s)=(Some(panSem.Return v),t)).
Proof.
intros C At Vl N E;let p:=eval hnf in collapse_cases in change(reached root start p s)in At;change(evaluate(p,s)=(Some(panSem.Return v),t))in E.
destruct(scoped_optional_exit _ _ _ _ _ _ _ _ At eq_refl E)as[(_ & Zero)|(Next & Rest)].
- assert(G:eval s(Cmp asm.Equal(Var Local(strlit "vl"))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(exact(branch_guard _ _ _ _ Vl)).
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Zero.
lazymatch type of Zero with context[evaluate(?call,s)]=>destruct(evaluate(call,s))as[[r|]u]eqn:R;[injection Zero as -> ->|];exfalso;exact(mpt_fail_cannot_finish s _ _ _ C R I)end.
- destruct(scoped_optional_exit _ _ _ _ _ _ _ _ Next eq_refl Rest)as[Child|(_ & Last)];[right;exact Child|left].
destruct(encoding_return s t (Var Local(strlit "node"))node v N Last)as(-> & ->);split;reflexivity.
Qed.
End Qza31.

Module Qza32.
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
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz35b.
Import Qz91b Qz4e.
Import Qz92b Qz916.
Import Qz92c Qz68.
Definition branch_record_words (q parent node idx:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(delete_branch_writes parent node idx) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(delete_branch_writes parent node idx) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem allocated_branch_record_words {F}(s t:state 64 F) fp sp parent node idx:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->
evaluate(allocating_push false,s)=(None,t) ->exists q,
has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(branch_record_words q parent node idx)(memory t).
Proof.
intros C Sp Fp Range Top N I E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "fr2")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr2" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr2"=k)in Eq;congruence|exact W]. }
destruct(branch_push_effect entry u q parent node idx Q (Other top_key parent ltac:(discriminate) Top) (Other (strlit "node") node ltac:(discriminate) N) (Other (strlit "idx") idx ltac:(discriminate) I) Fill)as(G & New & Par & Stores).
exists q;split;[apply leave_word;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-;rewrite read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qza32.

Module Qza33.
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
Definition retained_path_root {F}(s t:state 64 F)h hp live kinds r kind:=
exists next more ks,split_path_pool t h next more ks /\more r /\ks r=kind /\
(forall n,live n ->more n /\ks n=kinds n) /\
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len).
Lemma retained_fresh_root {F}(s t:state 64 F)h hp live kinds next kind:
split_path_pool s h hp live kinds ->
split_path_pool t h next(fun n=>live n \/n=hp)(extended_kind kinds hp kind) ->
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next(fun n=>live n \/n=hp)(extended_kind kinds hp kind) k l) ->
retained_path_root s t h hp live kinds hp kind.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _) P Buf.
exists next,(fun n=>live n \/n=hp),(extended_kind kinds hp kind).
split;[exact P|split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|split;[|exact Buf]]]].
intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|];[|reflexivity]].
exfalso;pose proof(proj1 Blocks hp In)as Fit;destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia.
Qed.
Lemma retained_root_prefix {F}(s mid t:state 64 F)h hp newhp live kinds r kind:
(forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h newhp live kinds k l) ->
retained_path_root mid t h newhp live kinds r kind ->retained_path_root s t h hp live kinds r kind.
Proof.
intros Keep(next & more & ks & Pool & In & K & Old & Buf);exists next,more,ks;split;[exact Pool|split;[exact In|split;[exact K|split;[exact Old|intros;apply Buf,Keep;assumption]]]].
Qed.
End Qza33.

Module Qza34.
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
Import Qza32 Qza33.
Inductive saved_trie_frame:Type:=
|saved_extension (q node seg len:word 64)
|saved_branch (q node idx:word 64).
Definition saved_address f:=match f with saved_extension q _ _ _|saved_branch q _ _=>q end.
Definition saved_top (fs:list saved_trie_frame):word 64:=match fs with []=>n2w 0|f::_=>saved_address f end.
Definition saved_words f parent:=match f with
|saved_extension q n k l=>extension_record_words q parent n k l
|saved_branch q n i=>branch_record_words q parent n i end.
Definition no_saved_words:heap_assertion.
Proof. refine {|cells:=fun _=>False;holds:=fun _=>True|};auto. Defined.
Fixpoint saved_stack_words fs:heap_assertion:=match fs with
|[]=>no_saved_words
|f::rest=>separating_conjunction(saved_words f(saved_top rest))(saved_stack_words rest)end.
Definition saved_frame_data {F}(s:state 64 F) h hp live kinds f:=match f with
|saved_extension _ n k l=>live n /\kinds n=extension_block /\split_buffer s h hp live kinds k l
|saved_branch _ n i=>live n /\kinds n=branch_block /\w2n i<16 end.
Lemma retained_stack_data {F}(s t:state 64 F)h hp live kinds r kind fs:
retained_path_root s t h hp live kinds r kind ->List.Forall(saved_frame_data s h hp live kinds)fs ->
exists hp2 more ks,split_path_pool t h hp2 more ks /\more r /\ks r=kind /\List.Forall(saved_frame_data t h hp2 more ks)fs.
Proof.
intros(hp2 & more & ks & P & In & K & Old & Buf)Frames;exists hp2,more,ks;split;[exact P|split;[exact In|split;[exact K|]]].
induction Frames as[|f fs D Tail IH];constructor;[|exact IH].
destruct f as[q n k l|q n i];cbn[saved_frame_data]in *;destruct D as(L & Tag & B);destruct(Old n L)as(L2 & Same);rewrite Same;auto.
Qed.
Lemma saved_words_range f parent a:
w2n(saved_address f)+40<=dimword 64 ->cells(saved_words f parent)a ->
w2n(saved_address f)<=w2n a /\w2n a<w2n(saved_address f)+40.
Proof.
destruct f as[q n k l|q n i];intros Cap (off & w & Entry & ->);change(w2n q+40<=dimword 64)in Cap;
assert(Small:off<=32)by(repeat destruct Entry as[Eq|Entry];try contradiction;injection Eq as <- <-;lia);
cbn[saved_address];rewrite frame_slot_offset by lia;lia.
Qed.
Lemma saved_stack_above fs low a:
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->
cells(saved_stack_words fs)a ->low<=w2n a.
Proof.
intros Frames;induction Frames as[|f tail [B Cap] F IH];[intros []|intros [Here|Later];[pose proof(saved_words_range _ _ _ Cap Here);lia|exact(IH Later)]].
Qed.
Lemma preserve_saved_stack fs low (m m':word_heap):
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->
(forall a,low<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(saved_stack_words fs)m'.
Proof.
intros F Keep;apply holds_local;intros a Cell;apply Keep;exact(saved_stack_above _ _ _ F Cell).
Qed.
Lemma push_saved_stack f fs floor (m m':word_heap):
w2n(saved_address f)+40<=floor ->floor<=dimword 64 ->
List.Forall(fun g=>floor<=w2n(saved_address g) /\w2n(saved_address g)+40<=dimword 64)fs ->
(forall a,floor<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->
holds(saved_words f(saved_top fs))m' ->holds(saved_stack_words(f::fs))m'.
Proof.
intros Room Cap F Keep Old New;split;[|split;[exact New|exact(preserve_saved_stack _ _ _ _ F Keep Old)]].
intros a Here Later;pose proof(saved_words_range f (saved_top fs) a ltac:(lia) Here);pose proof(saved_stack_above _ _ _ F Later);lia.
Qed.
End Qza34.

Module Qza35.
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
Import Qza32 Qza34.
Definition saved_stack_at {F}(s:state 64 F)low fs:=
deletion_stack(memory s)low(List.map saved_address fs) /\
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs /\
holds(saved_stack_words fs)(memory s).
Inductive pending_trie_push:=push_extension_data (node key len:word 64)|push_branch_data (node idx:word 64).
Definition pending_is_extension p:=match p with push_extension_data _ _ _=>true|_=>false end.
Definition pending_frame p q:=match p with push_extension_data n k l=>saved_extension q n k l|push_branch_data n i=>saved_branch q n i end.
Definition pending_inputs {F}(s:state 64 F)p:=match p with
|push_extension_data n k l=>has_word s(strlit "node")n /\has_word s(strlit "seg")k /\has_word s(strlit "sl")l
|push_branch_data n i=>has_word s(strlit "node")n /\has_word s(strlit "idx")i end.
Lemma pending_record {F}(s t:state 64 F)p fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->pending_inputs s p ->evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->
exists q,has_word t top_key q /\holds(saved_words(pending_frame p q)parent)(memory t).
Proof.
intros C Sp Fp B Top Fields Run;destruct p as[n k l|n i].
- destruct Fields as(N & K & L);destruct(allocated_extension_record_words s t fp sp parent n k l C Sp Fp B Top N K L Run)as(q & T & _ & _ & _ & W);exists q;auto.
- destruct Fields as(N & I);destruct(allocated_branch_record_words s t fp sp parent n i C Sp Fp B Top N I Run)as(q & T & _ & _ & _ & W);exists q;auto.
Qed.
Theorem install_saved_trie_frame {F}(s t:state 64 F)p fp sp fs:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->pending_inputs s p ->
evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->
exists q,has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\saved_stack_at t(w2n q)(pending_frame p q::fs) /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Bound Top (Stack & Ranges & Old) Inputs Run.
assert(PTop:saved_top fs=parent_of(List.map saved_address fs))by(destruct fs;reflexivity).
assert(Loc:Qz35c.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz35c.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
destruct(allocated_deletion_stack _ s t sp fp(List.map saved_address fs)C Sp Fp Bound (eq_rect _ (has_word s top_key)Top _ PTop)Stack Loc Run)as(q & Tf & G & Floor & Cap & Next & Keep).
destruct(pending_record s t p fp sp(saved_top fs)C Sp Fp ltac:(lia)Top Inputs Run)as(q' & Tf' & Words).
unfold has_word in Tf';rewrite Tf in Tf';injection Tf' as <-.
assert(Addr:saved_address(pending_frame p q)=q)by(destruct p;reflexivity).
exists q;split;[exact Tf|split;[exact G|split;[exact Floor|split;[exact Cap|split;[|exact Keep]]]]].
split;[cbn[List.map];rewrite Addr;exact Next|split].
- constructor;[rewrite Addr;pose proof(w2n_lt sp);lia|].
eapply List.Forall_impl;[|exact Ranges];cbv beta;intros f [Lo Room];split;lia.
- apply(push_saved_stack (pending_frame p q)fs(w2n sp)(memory s)(memory t));[rewrite Addr;exact Cap|pose proof(w2n_lt sp);lia|exact Ranges|exact Keep|exact Old|exact Words].
Qed.
End Qza35.

Module Qza36.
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
Import Qza34 Qza35.
Theorem reached_saved_trie_push {F}(start s t:state 64 F)p h hp live kinds hdr sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(allocating_push(pending_is_extension p))s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->
List.Forall(saved_frame_data s h hp live kinds)fs ->pending_inputs s p ->saved_frame_data s h hp live kinds(pending_frame p sp) ->
evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->lower<=clock t ->
exists q,has_word t top_key q /\has_word t(strlit "go")(n2w 1) /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n hp<=w2n q /\w2n q+40<=w2n sp /\saved_stack_at t(w2n q)(pending_frame p q::fs) /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\List.Forall(saved_frame_data t h hp live kinds)(pending_frame p q::fs) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l).
Proof.
intros M B Prior Saved At Pool T Low Sp Top Stack Frames Inputs New Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(Obs:delete_allocation_site(allocating_push(pending_is_extension p))=true)by(destruct p;reflexivity).
destruct(delete_push_arena_observer start s _ lower M B Prior Saved Obs At ltac:(lia))as(hp0 & fp & sp0 & (Heap & Fp & S) & Ord).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
destruct Ord as(L & Cap & FrameLow & High & _).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
assert(Pos:0<w2n fp)by(unfold scratchStart in FrameLow;lia).
destruct(install_saved_trie_frame s t p fp sp fs C Sp Fp ltac:(lia)Top Stack Inputs Run)as(q & R & G & Floor & Room & StackT & Keep).
assert(Loc:Qz35c.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz35c.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
destruct(framed_delete_push _ s t h hp live kinds hdr fp sp(saved_top fs)C Sp Fp ltac:(lia) ltac:(lia) Top Loc Pool T Low Run)as(P & T2 & Buf).
assert(Move:forall f,saved_frame_data s h hp live kinds f ->saved_frame_data t h hp live kinds f)by(intros f;destruct f;cbn[saved_frame_data];intuition).
exists q;split;[exact R|split;[exact(finished_push_active _ _ _ Run)|split;[exact G|split;[lia|split;[exact Room|split;[exact StackT|split;[exact P|split;[exact T2|split;[|exact Buf]]]]]]]]].
constructor;[apply Move;destruct p;exact New|eapply List.Forall_impl;[exact Move|exact Frames]].
Qed.
End Qza36.

Module Qza37.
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
Import Qza34 Qza35 Qza36 Qz92d Qz440 Qza29.
Definition branch_descent_state {F}(t:state 64 F)h hp live kinds hdr node key len level fs j q child:=
let frames:=saved_branch q node(n2w j)::fs in
j<16 /\live_child live child /\has_word t(strlit "node")child /\has_word t(strlit "level")(level+n2w 1)%w /\
has_word t(strlit "go")(n2w 1) /\has_word t top_key q /\has_word t(strlit "key")key /\has_word t(strlit "klen")len /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\saved_stack_at t(w2n q)frames /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\List.Forall(saved_frame_data t h hp live kinds)frames /\split_buffer t h hp live kinds key len.
Theorem indexed_branch_descent {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start delete_index_binding s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(delete_index_binding,s)=(None,t) ->lower<=clock t ->
exists j q,branch_descent_state t h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Buf Table Low N K Len Lv Less Sp Top Stack Frames E Time.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & u & Read & Hit & Run & ->).
destruct(small_nibble_index s _ (proj2(separated_nibble_data s h hp live kinds key len Buf) _ Less))as(j & Small & Scalar).
rewrite n2w_w2n in Scalar;change(eval s delete_key_index=Some v)in Read;unfold delete_key_index in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,Lv in Read.
change(eval s(LoadByte(Const(key+(level+n2w 0))%w))=Some v)in Read;rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as <-.
set(entry:=set_var(strlit "idx")(ValWord(n2w j))s)in *.
assert(Old:forall k w,k<>strlit "idx" ->has_word s k w ->has_word entry k w)by(intros k w Ne V;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Id:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Old (strlit "node") node ltac:(discriminate) N)as En.
assert(J:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(reached_saved_trie_push start entry u(push_branch_data node(n2w j))h hp live kinds hdr sp fs lower M B Prior Saved Hit Pool Table Low Sp (Old top_key (saved_top fs) ltac:(discriminate) Top)Stack Frames(conj En Id)(conj In(conj Kind J))Run Time)as(q & T & Go & G & Floor & Room & StackU & P & Tab & Data & Keep).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(delete_push_arena_observer start entry (allocating_push false) lower M B Prior Saved eq_refl Hit ltac:(change(lower<=clock u)in Time;lia))as(base & fp & sp0 & (Heap & Fp & S) & O).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Heap;rewrite Hp in Heap;injection Heap as <-.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite Sp in S;injection S as <-.
destruct O as(_ & Hcap & Fcap & Space & _);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
pose proof(allocated_branch_selects_child entry u node(n2w j)(saved_top fs)sp fp(path_code _ _(proj1 M)_ _ Hit)Sp Fp Space (Old top_key (saved_top fs) ltac:(discriminate)Top)En Id J ltac:(lia) Run)as Child.
rewrite w2n_n2w,N.mod_small in Child by(change(j<18446744073709551616);lia).
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;specialize(Edge j Small).
pose proof(branch_push_level entry u level (Old (strlit "level") level ltac:(discriminate)Lv)Run)as Level.
assert(Stay:forall k w,k<>strlit "idx" ->framed k(allocating_push false)=true ->has_word s k w ->has_word u k w).
{ intros k w Ne Frame V;unfold has_word;rewrite(framed_sound k _ Frame _ _ _ Run Logic.I);apply Old;assumption. }
exists j,q;cbv zeta;unfold branch_descent_state;cbv zeta.
split;[exact Small|split;[exact Edge|split;[apply leave_word;[discriminate|exact Child]|split;[apply leave_word;[discriminate|exact Level]|split;[apply leave_word;[discriminate|exact Go]|split;[apply leave_word;[discriminate|exact T]|split;[apply leave_word;[discriminate|exact(Stay (strlit "key") key ltac:(discriminate)eq_refl K)]|split;[apply leave_word;[discriminate|exact(Stay (strlit "klen") len ltac:(discriminate)eq_refl Len)]|]]]]]]]].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj StackU(conj P(conj Tab(conj Data(Keep _ _ Buf)))))].
Qed.
End Qza37.

Module Qza38.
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

Import Qza0e Qza0d Qz9c3 Qz9cc.
Definition delete_branch_arm:=match kind_dispatch with If _ _ (If _ _ arm)=>arm|_=>panLang.Skip end.
Lemma terminal_empty_branch_arm {F}(s t:state 64 F) node keylen:
has_word s(strlit "level")keylen ->has_word s(strlit "klen")keylen ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->evaluate(delete_branch_arm,s)=(None,t) ->
t=set_var(strlit "res")(ValWord node)s.
Proof.
intros Level Len N Cell Run.
let g:=eval hnf in delete_branch_arm in change(evaluate(g,s)=(None,t))in Run.
lazymatch type of Run with evaluate(If ?g _ _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);rewrite(take_true _ _ _ _ G)in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s(Cmp _ ?x _)]=>set(field:=x)in * end.
cbn[eval]in Run;fold field in Run;destruct(eval s field)as[v|]eqn:Read;[|discriminate Run].
pose proof(node_field_value s node 168(n2w 0)v N Cell Read)as ->.
change(evaluate(Assign Local(strlit "res")(Var Local(strlit "node")),s)=(None,t))in Run.
exact(assign_from_word _ _ _ _ _ N Run).
Qed.
End Qza38.

Module Qza39.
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
Import Qz16 Qzd4 Qz440 Qz2.
Lemma collapse_child_reads {F}(s:state 64 F) h hp live kinds node j val ck:
mapped s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
eval s(panLang.Load One in_child_slot)=Some val ->
eval(set_var(strlit "child")val s)(panLang.Load One(increment(strlit "child")(n2w 0)))=Some ck ->
exists child,val=ValWord child /\live child /\child<>n2w 0 /\
memory s(slot_address node j)=panSem.Word child /\ck=Val(memory s child) /\
theWord(memory s child)=trie_block_tag(kinds child).
Proof.
intros (_ & M) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) In K Node Idx Small Read Kind.
set(one:=set_var(strlit "child")val s) in *.
assert(V:FLOOKUP(locals one)(strlit "child")=Some val) by (unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval increment extra.OPT_MMAP] in Kind;rewrite V in Kind;destruct val as [[child] | | ];try discriminate Kind.
change (mem_load One (child+(n2w 0+n2w 0))%w (memaddrs one) (memory one) (structs one)=Some ck) in Kind;rewrite !(proj1 WORD_ADD_0) in Kind.
assert(A:eval s in_child_slot=Some(ValWord(node+n2w(32+j*8))%w)).
{ unfold in_child_slot,named;cbn [eval extra.OPT_MMAP];rewrite Node,Idx.
change(Some(ValWord(node+(n2w 32+((n2w j*n2w 8)+n2w 0)))%w)=Some(ValWord(node+n2w(32+j*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
pose proof(read_cell_word s in_child_slot _ child A Read) as Slot.
cbn [mem_load mem_load_f is_wf_shape] in Kind;destruct(classical_dec _) as [Dom|];[|discriminate Kind].
change(memaddrs s child)in Dom;rewrite M in Dom.
assert(Non:child<>n2w 0)by(intro E;subst child;destruct(ordinary_cell _ Dom)as[Bad _];change(sourceBase<=0)in Bad;unfold sourceBase in Bad;lia).
destruct(Graph node In)as(_ & Edges);rewrite K in Edges;specialize(Edges j Small).
change(live_child live(theWord(memory s(node+n2w(32+j*8))%w)))in Edges;rewrite Slot in Edges.
destruct Edges as[Bad|Member];[contradiction|].
change(Some(Val(memory s child))=Some ck)in Kind;injection Kind as <-.
exists child;split;[reflexivity|split;[exact Member|split;[exact Non|split;[exact Slot|split;[reflexivity|exact(proj1(Graph child Member))]]]]].
Qed.
End Qza39.

Module Qza3a.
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
Import Qza39 Qz361 Qz338 Qz9a.
Theorem collapse_selected_allocation {F}root(start s t:state 64 F)h hp live kinds node j ret:
mapped s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
reached root start collapse_one s ->evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->
exists child entry last,live child /\child<>n2w 0 /\kinds child<>hashed_block /\
entry=set_var(strlit "ck")(ValWord(trie_block_tag(kinds child)))(set_var(strlit "child")(ValWord child)s) /\
reached root start collapse_alloc entry /\evaluate(collapse_alloc,entry)=(Some(panSem.Return ret),last) /\
t=set_locals(locals t)last.
Proof.
intros M Pool In K N Id Small Site E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(val & u & Read & _ & At & R & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At R)as(ck & last & TagRead & _ & Hit & Body & ->).
destruct(collapse_child_reads s h hp live kinds node j val ck M Pool In K N Id Small Read TagRead)as(child & -> & Member & Non & Slot & -> & Tag).
set(one:=set_var(strlit "child")(ValWord child)s)in *.
set(entry:=set_var(strlit "ck")(Val(memory s child))one)in *.
pose proof(returning_mpt_guard_false _ _ _ entry last ret (proj1 M) Body)as G.
assert(V:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof G as Test;cbn[eval]in Test;rewrite V in Test.
destruct(memory s child)as[w]eqn:Cell.
change(w=trie_block_tag(kinds child))in Tag;subst w.
assert(NotHash:kinds child<>hashed_block)by(intro H;rewrite H in Test;discriminate Test).
assert(Reach:reached root start collapse_alloc entry).
{ eapply reached_child;[exact Hit|apply seq_right_run;rewrite (evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity]. }
exists child,entry,last;split;[exact Member|split;[exact Non|split;[exact NotHash|split;[unfold entry;try rewrite Cell;reflexivity|split;[exact Reach|split;[exact(after_mpt_guard _ _ _ entry last ret (proj1 M) Body)|reflexivity]]]]]].
Qed.
End Qza3a.

Module Qza3b.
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
Import Qz362.
Lemma binding_byte_prefix {F}k sh f args a b q root(start s t:state 64 F)ret:
reached root start(DecCall k sh f args(Seq(StoreByte a b)q))s ->
evaluate(DecCall k sh f args(Seq(StoreByte a b)q),s)=(Some(panSem.Return ret),t) ->
exists mid last,evaluate(DecCall k sh f args(StoreByte a b),s)=(None,leave_local s mid k) /\
reached root start q mid /\evaluate(q,mid)=(Some(panSem.Return ret),last) /\t=leave_local s last k /\
exists vs pc ls rt val z,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\evaluate(StoreByte a b,set_var k val(set_locals(locals s)z))=(None,mid).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
destruct(evaluate(Seq(StoreByte a b)q,_))as[r last]eqn:Body;injection E as -> <-.
destruct(after_byte_store _ _ _ _ _ _ Body)as(mid & Byte & Tail).
assert(Enter:entry_call s f args pc ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
assert(Hit:reached root start q mid).
{ eapply reached_child;[eapply reached_child;[exact Site|apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T;eapply continuation_run;eassumption]|apply seq_right_run;exact Byte]. }
exists mid,last;split;[|split;[exact Hit|split;[exact Tail|split;[reflexivity|exists vs,pc,ls,rt,v,z;repeat first[assumption|split]]]]].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Tick,fix_clock_evaluate,Call,Sh,Byte;reflexivity.
Qed.
End Qza3b.

Module Qza3c.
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
Import alignment.
Import Qza28 Qz9d Qz911 Qz913.
Lemma collapse_index_buffer {F}(s t:state 64 F)(h hp next:word 64)live kinds j:
has_word s(strlit "nib")hp ->has_word s(strlit "idx")(n2w j) ->j<16 ->
w2n h+16<=w2n hp ->aligned 3 hp ->w2n hp+8<=w2n next ->trie_blocks(w2n hp)live kinds ->
evaluate(StoreByte(named "nib")(named "idx"),s)=(None,t) ->
split_buffer t h next live kinds hp(n2w 1) /\locals t=locals s /\globals t=globals s /\
unchanged_around_bytes s t(w2n hp)8.
Proof.
intros N I Small Low Align Fit Blocks Run.
assert(Size:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(small_store s t (named "nib") (named "idx") hp (n2w j) N I Size Run)as(Byte & _).
split;[|exact(byte_write_range (named "nib") (named "idx") s t hp (w2n hp) 8 N ltac:(lia) Run)].
apply(newly_allocated_split_buffer t h hp next live kinds (n2w 1) Low Align Blocks).
split;[change(w2n hp+1<=w2n next);lia|].
intros i B;change(i<1)in B;assert(i=0)by lia;subst i;rewrite(proj1 WORD_ADD_0);exact Byte.
Qed.
End Qza3c.

Module Qza3d.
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
Import alignment.
Import Qz2b5 Qza3c Qza28 Qz9d Qz9f Qz4f Qz86 Qz63.
Definition collapse_byte_prefix:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[Const(n2w 8)](StoreByte(named "nib")(named "idx")).
Theorem collapse_byte_prefix_frame {F}(s t:state 64 F)h hp fp sp live kinds hdr j:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_byte_prefix,s)=(None,t) ->
let next:=heap_next hp(n2w 8)in
split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low Id Small E.
pose proof Pool as(out & dst & sec & _ & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
pose proof O as(_ & _ & _ & _ & _ & Align & _).
pose proof E as Run;destruct(normal_bind _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & mid & [= <-] & L & Alloc & Byte & ->).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C P O L Alloc)as(-> & Fit & Pz & Oz & Mem).
change(w2n hp+8<=w2n(heap_next hp(n2w 8)))in Fit.
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:has_word entry(strlit "nib")hp /\has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct N as(N & I).
destruct(collapse_index_buffer entry mid h hp(heap_next hp(n2w 8))live kinds j N I Small Room Align Fit Blocks Byte)as(Buf & _ & G & Around).
set(final:=leave_local s mid(strlit "nib"))in *.
assert(Gf:forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals final)k=FLOOKUP(globals s)k).
{ intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s final _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp \/w2n hp+8<=w2n a ->memory final a=memory s a)by(intros a B;change(memory mid a=memory s a);rewrite(Around a B);change(memory z a=memory s a);rewrite Mem;reflexivity).
assert(Hp:FLOOKUP(globals final)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 8))))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 8))));rewrite G;exact(proj1 Pz)).
split;[apply(split_pool_fresh_bytes s final h hp (heap_next hp(n2w 8)) live kinds _ _ Pool Align ltac:(lia) Run Hp);[intros k [<-|[<-|[]]];apply Gf;cbn;tauto|intros;apply Keep;left;assumption]|].
split;[apply(sponge_block_table_frame s final hdr hdr Table(N.le_refl _));[apply Gf;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Keep;left;lia]|].
split;[exact Buf|split;intros a B;apply Keep;[right;destruct Oz as(_ & Cap & Fp & _);lia|left;exact B]].
Qed.
End Qza3d.

Module Qza3e.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz922 Qz6f8 Qz8ad.
Import Qz35c.
Import Qz93f.
Import Qz361.
Definition collapse_nibble_observer(p:prog 64):bool:=match p with
|DecCall k _ f _ (Seq (StoreByte _ _) _) => bool_decide(k=strlit "nib") && bool_decide(f=strlit "alloc")
|_=>false end.


Example collapse_nibble_excludes_writers:forallb(excluded_entry collapse_nibble_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example collapse_nibble_excludes_initializers:forallb(excluded_entry collapse_nibble_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem collapse_nibble_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->saved_pair_words Qz1e.entry_call s lower ->
reached Qz1e.entry_call s collapse_alloc u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena collapse_nibble_observer s u collapse_alloc lower collapse_nibble_excludes_writers collapse_nibble_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qza3e.

Module Qza3f.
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
Import Qza3b Qz361 Qza3d Qz9d Qz9f Qza3e.
Definition collapse_node_choice:=match collapse_alloc with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Theorem installed_collapse_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz1e.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s |+ (strlit "nib",ValWord hp)) /\split_path_pool mid h next live kinds /\
sponge_block_table mid hdr /\split_buffer mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=leave_local s last(strlit "nib").
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(path_code _ _(proj1 M)_ _ Site)as C.
destruct(collapse_nibble_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp0 & fp & sp & Ptr & Ord).
pose proof Pool as(out & dst & sec & H & _);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as <-.
destruct(binding_byte_prefix _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid & last & Prefix & Hit & Tail & End & vs & pc & ls & rt & val & z & [= <-] & L & Alloc & Byte).
destruct(collapse_byte_prefix_frame s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P & T & B & High & Below).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C Ptr Ord L Alloc)as(-> & _).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:has_word entry(strlit "nib")hp)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia) Byte)as(Loc & _).
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below End)))) )]]].
Qed.
End Qza3f.

Module Qza40.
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
Import Qz9bf Qz997 Qz1c5.
Import Qz9c1 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz996 Qz34a Qz995 Qz361 Qz389.
Import Qz9ba Qz9eb.
Import Qz9c0.
Theorem returning_extension_constructor {F}(start s t:state 64 F) h hp live kinds hdr nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table N L Ch In Run.
destruct(split_extension_paths start s t h hp live kinds nib len child ret M B Site Pool Buf N L Ch In Run) as(R & P).
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl Site)as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_fresh s t hp ret(path_code _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_ & Size & Limit & G & Mem).
split;[exact R|split;[exact P|split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|]]].
intros addr Bound;apply Mem;right;change(w2n(heap_next hp(n2w 56))<=scratchStart)in Limit;lia.
Qed.
Theorem tail_returning_extension {F}(start s t:state 64 F) h hp live kinds hdr x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args call M B At Pool Buf Low Table Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
destruct(returning_extension_constructor start entry u h hp live kinds hdr nib len child ret M B Site Pool Buf Low Table N Len Ch Valid Run)as(R & P & T & Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End Qza40.

Module Qza41.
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
Import Qz363 Qza40 Qza3f Qz361.
Theorem collapse_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a)) \/
(kinds child<>branch_block /\reached Qz1e.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz1e.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(ext:=call)in *;change q with collapse_concat in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
left;split;[exact Kind|eapply(tail_returning_extension start s u h hp live kinds hdr (named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|exact Low|exact T|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End Qza41.

Module Qza42.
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
Import Qz995 Qz363 Qz361 Qz312 Qza2c Qza40.
Definition collapse_cat_choice:=match collapse_concat with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition collapse_path_sum:exp 64:=Op asm.Add[Const(n2w 1);collapse_child_len].
Theorem collapse_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz1e.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(leaf:=call)in *;set(ext:=q)in * end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?v;?n],_)=_=>exact(tail_returning_leaf start s u h hp live kinds hdr x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Low Table Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(returning_tail_data s t _ _ ret E)as(vs & pc & ls & rt & u & Args & _).
change(extra.OPT_MMAP(eval s)[named "cat";collapse_path_sum;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;cbn[stored_edges]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_returning_extension start s t h hp live kinds hdr x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat Sum Read E)end.
Qed.
End Qza42.

Module Qza43.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza2a Qza2d Qz35d Qz360 Qz1d0 Qz312 Qza2e.
Import Qz361 Qza42.
Theorem collapse_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")seg ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_concat,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s collapse_child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")(n2w 1) /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "child")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en collapse_child_len=Some(ValWord bl)).
{ unfold collapse_child_len;cbn[eval];rewrite(increment_eval en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(collapse_cat_constructor start en last h(heap_next hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(V & Own & T & Final).
exists(heap_next hp(n2w 1+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End Qza43.

Module Qza44.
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
Import Qz2ac Qza3a Qza3f Qza41 Qza43.
Theorem returning_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(collapse_selected_allocation _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At) Pool In Kind Node Id Small At E)as(child & en & last & Member & Non & NotHash & -> & Site & Run & End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(I:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(installed_collapse_nibble start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)
as(mid & final & Choice & Tail & Loc & P & T & Buf & High & Below & Finish).
assert(Args:has_word mid(strlit "nib")hp /\has_word mid(strlit "child")child /\has_word mid(strlit "ck")(trie_block_tag(kinds child)))by(unfold has_word;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N & Ch & K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r,ret=ValWord r ->path_returned_root final h r ->sponge_block_table final hdr ->
(forall a,scratchStart<=w2n a ->memory final a=memory mid a) ->
exists root,ret=ValWord root /\path_returned_root t h root /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a)).
{ intros r R P0 T0 H;exists r;rewrite End;rewrite Finish;split;[exact R|split;[exact P0|split;[exact T0|]]].
intros a Up;change(memory final a=memory s a);rewrite H by exact Up;exact(High a Up). }
destruct(collapse_node_selection start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)
as[(_ & R & P0 & T0 & H)|(NotBranch & Hit & Cat)];[eapply Lift;eassumption|].
assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block in *;intuition congruence).
destruct(collapse_concat_paths start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r & R & P0 & T0 & H).
exact(Lift r R P0 T0 H).
Qed.
End Qza44.

Module Qza45.
Import Qz9c4.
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
Import Qz9bb Qz50 Qz425 Qz9b7.
Import Qz9bc Qz8f3.
Import Qz998.
Lemma framed_branch_value_store (track:bool) {F}(s t:state 64 F) h hp live kinds hdr node off rhs value:
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->(off=160 \/off=168) ->
(index_table_frame track) s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->eval s rhs=Some(ValWord value) ->
evaluate(panLang.Store(increment(strlit "node")(n2w off))rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\locals t=locals s /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
memory t(node+n2w off)%w=panSem.Word value /\(forall a,a<>(node+n2w off)%w ->memory t a=memory s a).
Proof.
intros Pool In K I Table Low N V E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(stored_word s t _ rhs _ _ (increment_eval _ _ _ _ N)V E)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ apply(heap_frame _ (fun a=>a=(node+n2w 160)%w \/a=(node+n2w 168)%w)(memory s)(memory t));[|exact(branch_payload_separates (w2n hp)kinds live node ltac:(lia) Blocks In K)|exact Graph].
intros a H;apply Away;destruct I as[->| ->];tauto. }
assert(Off:forall i,List.In i [off] ->i+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->i<>32 /\i<>40)).
{ intros i [<-|[]];rewrite K;destruct I as[->| ->];cbn;intuition discriminate. }
assert(W:writes_within(node_changed node [off])(memory s)(memory t))by(intros a H;apply Away;intros ->;apply H;exists off;cbn;auto).
destruct(pool_node_change s t h hp live kinds node [off] _ Pool In Off E G Post W)as(P & Buf).
split;[exact P|split;[|exact(conj L(conj Buf(conj Cell Away)))]].
apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Cap;apply Away;intros ->;specialize(Above node In);rewrite frame_slot_offset in Cap by(destruct I;lia);lia.
Qed.
Definition branch_value_store {F} := @framed_branch_value_store true F.
End Qza45.

Module Qza46.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.

Import Qza45 Qz5f1.
Theorem terminal_value_exit {F} root(start s t:state 64 F)h hp live kinds hdr node len:
reached root start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->
exists u,reached root start collapse_delete_site u /\evaluate(collapse_delete_site,u)=(None,t) /\
locals u=locals s /\split_path_pool u h hp live kinds /\sponge_block_table u hdr /\
memory u(node+n2w 160)%w=panSem.Word(n2w 0) /\memory u(node+n2w 168)%w=panSem.Word(n2w 0) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr).
Proof.
intros Site Pool In Kind Low Table N Level Len Value Run.
let p:=eval hnf in delete_branch_arm in change(evaluate(p,s)=(None,t))in Run;change(reached root start p s)in Site.
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g yes no s _ G))as Test;rewrite(take_true _ _ _ _ G)in Run end.
destruct(memory s(node+n2w 168)%w)as[w]eqn:Cell;assert(Nz:w<>n2w 0)by(intros ->;contradiction).
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>set(guard:=g)in *;
assert(Chosen:eval s guard=Some(ValWord(n2w 0)))by(
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
unfold guard in *;lazymatch type of E with context[eval s(Cmp _ ?x _)]=>set(field:=x)in * end;
cbn[eval]in E|-*;fold field in E|-*;destruct(eval s field)as[v|]eqn:Read;[|discriminate E];
pose proof(node_field_value s node 168 w v N Cell Read)as ->;cbn[ValWord asm.word_cmp];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]);
pose proof(reached_child _ _ _ _ _ _ Test(branch_run guard yes no s _ Chosen))as Writes;rewrite(take_false _ _ _ _ Chosen)in Run end.
destruct(seq_done _ _ _ _ Run)as(mid & A & Rest).
pose proof(reached_child _ _ _ _ _ _ Writes(seq_right_run _ _ _ _ A))as After.
destruct(seq_done _ _ _ _ Rest)as(u & B & End).
pose proof(reached_child _ _ _ _ _ _ After(seq_right_run _ _ _ _ B))as Call.
destruct(branch_value_store s mid h hp live kinds hdr node 160 (Const(n2w 0))(n2w 0) Pool In Kind (or_introl eq_refl) Table Low N eq_refl A)as(P1 & T1 & L1 & Buf1 & C1 & Keep1).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite L1;exact N).
destruct(branch_value_store mid u h hp live kinds hdr node 168 (Const(n2w 0))(n2w 0) P1 In Kind (or_intror eq_refl) T1 Low Nm eq_refl B)as(P2 & T2 & L2 & Buf2 & C2 & Keep2).
exists u;split;[exact Call|split;[exact End|split;[exact(eq_trans L2 L1)|split;[exact P2|split;[exact T2|]]]]].
split;[rewrite Keep2;[exact C1|intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]|split;[exact C2|split]].
- intros k l Buf;exact(Buf2 k l(Buf1 k l Buf)).
- intros addr X Y;rewrite Keep2 by exact Y;apply Keep1,X.
Qed.
End Qza46.

Module Qza47.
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

Import Qz56 Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Theorem cleared_branch_scan {F}root(start s t:state 64 F)h hp live kinds hdr node ret:
code s=guest_table ->reached root start(function_body guestFn__collapse_branch)s ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(exists u last j,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\memory u=memory s /\
(forall ptr len,split_buffer s h hp live kinds ptr len ->split_buffer u h hp live kinds ptr len) /\t=set_locals(locals t)last).
Proof.
intros C At Node Empty Pool Table E.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in *;change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) E)as(mid & Scan & Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:has_word entry(strlit "node")node /\has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "idx")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne & I & J);assert(I0:idx_bounded entry)by(exists 0;split;[lia|exact J]).
destruct(collapse_scan_idx entry mid 0 ltac:(lia) I I0 Scan)as(j & Bound & Jm).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & End & _).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite(framed_sound(strlit "node")collapse_scan eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl & last & Read & _ & Site & Run & ->).
assert(V:vl=ValWord(n2w 0))by(apply(list_field_value mid(strlit "node")node 168(n2w 0)vl Nm);[change(memory mid(node+n2w 168)%w=panSem.Word(n2w 0));rewrite Mem;exact Empty|exact Read]);subst vl.
set(u:=set_var(strlit "vl")(ValWord(n2w 0))mid)in *.
assert(Loc:has_word u(strlit "node")node /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "vl")(n2w 0))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N & Id & Vl).
destruct(split_read_frame s u h hp live kinds Mem G Dom End)as(P & Buf).
assert(T:sponge_block_table u hdr)by(apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Scan) C)).
destruct(cleared_collapse_cases root start u last node ret Cu Site Vl N Run)as[(-> & ->)|(Child & Call)].
- left;exact(conj eq_refl(conj Mem(conj G(conj(P Pool)T)))).
- right;exists u,last,j;split;[exact Child|split;[exact Call|split;[exact Bound|split;[exact Id|split;[exact N|split;[exact(P Pool)|split;[exact T|split;[exact Mem|split;[exact Buf|reflexivity]]]]]]]]].
Qed.
End Qza47.

Module Qza48.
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
Import Qza47.
Theorem cleared_branch_call {F}root(start s t:state 64 F)h hp live kinds hdr node:
code s=guest_table ->reached root start collapse_delete_site s ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
evaluate(collapse_delete_site,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(exists u last j ret,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\memory u=memory s /\
(forall ptr len,split_buffer s h hp live kinds ptr len ->split_buffer u h hp live kinds ptr len) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At N Empty Pool Table E.
pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[named "node"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "node")=Some(ValWord node))in N;rewrite N in Args;injection Args as <-.
assert(Site:reached root start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some
([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(cleared_branch_scan root start entry z h hp live kinds hdr node rv C Site En Empty Pool Table Run)as[(-> & Mem & G & P & T)|(u & last & j & Reach & Tail & Bound & Id & Node & P & T & Mem & B & Eq)].
- left;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem(conj G(conj P T)))].
- right;exists u,last,j,rv;split;[exact Reach|split;[exact Tail|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[exact Mem|split;[exact B|rewrite Eq at 1;reflexivity]]]]]]]]].
Qed.
End Qza48.

Module Qza49.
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
Import Qza38 Qza46 Qza48.
Theorem terminal_branch_collapse {F}root(start s t:state 64 F)h hp live kinds hdr node len:
code s=guest_table ->reached root start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory t addr=memory s addr)) \/
(exists u last j ret,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At Pool In K Low Table N Level Len Non E.
destruct(terminal_value_exit root start s t h hp live kinds hdr node len At Pool In K Low Table N Level Len Non E)as(a & Site & Call & Loc & Pa & Ta & _ & Clear & Buf & Frame).
assert(Ca:code a=guest_table)by(rewrite <-(evaluate_code_invariant _ _ _ _ Call),(evaluate_code_invariant _ _ _ _ E);exact C).
assert(Na:has_word a(strlit "node")node)by(unfold has_word;rewrite Loc;exact N).
destruct(cleared_branch_call root start a t h hp live kinds hdr node Ca Site Na Clear Pa Ta Call)as[(Res & Mem & G & P & T)|(u & last & j & ret & Hit & Run & Bound & Id & Node & P & T & Mem & B & End)].
- pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & End & _).
destruct(split_read_frame a t h hp live kinds Mem G Dom End)as(_ & Bt).
left;split;[exact Res|split;[exact P|split;[exact T|split;[intros;apply Bt,Buf;assumption|intros;rewrite Mem;auto]]]].
- right;exists u,last,j,ret;split;[exact Hit|split;[exact Run|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[intros;apply B,Buf;assumption|split;[intros;rewrite Mem;auto|rewrite <-Loc;exact End]]]]]]]]].
Qed.
End Qza49.

Module Qza4a.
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
Import Qza44 Qza49 Qza38.
Theorem returning_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
assert(Away:forall a,scratchStart<=w2n a ->a<>(node+n2w 160)%w /\a<>(node+n2w 168)%w).
{ intros a Up;split;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
destruct(terminal_branch_collapse _ start s t h hp live kinds hdr node len (path_code _ _(proj1 M)_ _ At) At Pool In K Low Table N Lv Len Non E)
as[(R & P & T & _ & Frame)|(u & last & j & ret & Hit & Run & Small & Id & Node & P & T & _ & Frame & End)].
- exists node;split;[exact R|split;[apply pool_returned_root;exists hp,live,kinds;split;[exact P|right;exact In]|split;[exact T|intros a High;destruct(Away a High);auto]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(returning_single_child start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r & -> & Own & Tab & High).
exists r;rewrite End;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Own|split;[exact Tab|]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;destruct(Away a Up);auto.
Qed.
End Qza4a.

Module Qza4b.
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
Import Qz64 Qza34 Qza35 Qz35a.
Lemma saved_stack_frame {F}(s t:state 64 F)low fs:
saved_stack_at s low fs ->(forall a,low<=w2n a ->memory t a=memory s a) ->saved_stack_at t low fs.
Proof.
intros(Stack & Range & Words)Keep;split;[exact(stack_above _ _ _ _ Stack Keep)|split;[exact Range|exact(preserve_saved_stack fs low _ _ Range Keep Words)]].
Qed.
Lemma saved_stack_tail {F}(s:state 64 F)low f fs:
saved_stack_at s low(f::fs) ->saved_stack_at s low fs.
Proof.
intros((Lo & _ & _ & Stack) & R & _ & _ & Words);inversion R as[|? ? _ Range];subst.
split;[|exact(conj Range Words)]. destruct fs as[|g rest];[exact I|].
destruct Stack as(Next & Nz & Parent & More);split;[lia|exact(conj Nz(conj Parent More))].
Qed.
Theorem pop_saved_trie_frame {F}(s t:state 64 F)low f fs r:
saved_stack_at s low(f::fs) ->has_word s top_key(saved_address f) ->has_word s(strlit "res")r ->
evaluate(unwind_pop,s)=(None,t) ->
has_word t top_key(saved_top fs) /\has_word t(strlit "res")r /\saved_stack_at t low fs /\
memory t=memory s /\globals t=globals s.
Proof.
intros Full Top R E;pose proof Full as((Lo & NZ & Parent & _) & _).
assert(Link:memory s(saved_address f+n2w 0)%w=panSem.Word(saved_top fs))by(rewrite(proj1 WORD_ADD_0);destruct fs;exact Parent).
destruct(assignment_state _ _ _ _ E)as(v & Read & ->).
pose proof(frame_load_value s(saved_address f)0(saved_top fs)v Top Link Read)as ->.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R|split;[exact(saved_stack_tail s low f fs Full)|split;reflexivity]]].
Qed.
End Qza4b.

Module Qza4c.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.
Import Qz5d5 Qza4a Qza46.
Import Qza34 Qza35 Qza37 Qza4b Qz440 Qz9ab.
Lemma leave_branch_descent {F}(s t:state 64 F)h hp live kinds hdr n key len lev fs j q child:
branch_descent_state t h hp live kinds hdr n key len lev fs j q child ->
branch_descent_state (leave_local s t(strlit "k")) h hp live kinds hdr n key len lev fs j q child.
Proof.
intros(J & In & N & L & Go & T & K & Len & Rest);unfold branch_descent_state;cbv zeta;split;[exact J|split;[exact In|]].
repeat first[exact Rest|split;[apply leave_word;[discriminate|assumption]|]].
Qed.
Theorem proper_branch_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists j q,branch_descent_state t h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Nz KeyBuf Table Low N Key Len Lev Less Sp HeapBelow Top Stack Frames E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1e.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
let arm:=eval hnf in delete_branch_arm in change(evaluate(arm,u)=(None,z))in Run;change(reached Qz1e.entry_call start arm u)in Hit.
lazymatch type of Run with evaluate(If ?g ?l ?r,_)=_=>assert(Guard:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Lv,Ln;cbn[ValWord asm.word_cmp];destruct(bool_decide(level=len))eqn:Eq;[apply bool_decide_spec in Eq;subst;lia|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Hit(branch_run g l r u _ Guard))as Binding;rewrite(take_false _ _ _ _ Guard)in Run end.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 6) invalidate_site eq_refl (dispatch_locals s(theWord(memory s node))) u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
assert(Su:saved_stack_at u(w2n sp)fs).
{ apply(saved_stack_frame s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(saved_frame_data u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[saved_frame_data]in *;intuition. }
destruct(indexed_branch_descent start u z h hp live kinds hdr node key len level sp fs lower M B Prior Saved Binding Pu In Kind (Buf _ _ KeyBuf) Tu Low
(Keep (strlit "node") node ltac:(discriminate)ltac:(discriminate) N)(Keep (strlit "key") key ltac:(discriminate)ltac:(discriminate) Key)Ln Lv Less SpU (Keep top_key (saved_top fs) ltac:(discriminate)ltac:(discriminate) Top) Su Fu Run Time)as(j & q & Result).
pose proof(proj1 Result)as Small.
assert(Slot:slot_at(memory u)node j=slot_at(memory s)node j).
{ unfold slot_at,slot_address;rewrite Away;[reflexivity| | |];intros Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists j,q;apply leave_branch_descent;rewrite <-Slot;exact Result.
Qed.
End Qza4c.

Module Qza4d.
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
Import Qza34 Qza35 Qza37 Qza4c Qz440.
Theorem proper_branch_iteration {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_loop s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
has_word s(strlit "go")(n2w 1) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
exists u j q,reached Qz1e.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\clock u<clock s /\
w2n(level+n2w 1)%w=w2n level+1 /\w2n(level+n2w 1)%w<=w2n len /\
branch_descent_state u h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At P In Kind Nz Buf Table Low N Key Len Lv Less Go Sp Floor Top Stack Frames E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
unfold erase_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Site:reached Qz1e.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ E)as CU.
destruct(proper_branch_row start(dec_clock s)u h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site P In Kind Nz Buf Table Low N Key Len Lv Less Sp Floor Top Stack Frames Row ltac:(lia))as(j & q & Result).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(Sum:w2n(level+n2w 1)%w=w2n level+1)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt len);lia]).
exists u,j,q;split;[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|split;[exact E|split;[lia|split;[exact Sum|split;[lia|exact Result]]]]].
Qed.
End Qza4d.

Module Qza4e.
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
Import Qza34 Qza35 Qza37 Qza4d Qz440 Qza25.
Definition saved_branch_cursor {F}(s:state 64 F)h hp live kinds hdr key len fs node level sp:=
live_child live node /\has_word s(strlit "node")node /\has_word s(strlit "level")level /\w2n level<=w2n len /\
has_word s(strlit "go")(n2w 1) /\has_word s top_key(saved_top fs) /\has_word s(strlit "key")key /\has_word s(strlit "klen")len /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\saved_stack_at s(w2n sp)fs /\
split_path_pool s h hp live kinds /\sponge_block_table s hdr /\List.Forall(saved_frame_data s h hp live kinds)fs /\split_buffer s h hp live kinds key len.
Definition is_saved_branch f:=match f with saved_branch _ _ _=>True|_=>False end.
Definition branch_chain_end (kinds:word 64->trie_block_kind)(node level len:word 64):=node=n2w 0 \/kinds node<>branch_block \/level=len.
Theorem follow_branch_chain {F}(start:state 64 F) h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->w2n hdr<=w2n h ->
forall s t fs node level sp,reached Qz1e.entry_call start erase_loop s ->evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
exists u extra next lev top,reached Qz1e.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\
saved_branch_cursor u h hp live kinds hdr key len(extra++fs)next lev top /\branch_chain_end kinds next lev len /\
w2n lev=w2n level+N.of_nat(List.length extra) /\clock u<=clock s /\List.Forall is_saved_branch extra /\(extra=[] ->branch_chain_end kinds node level len).
Proof.
intros M B Prior Saved Low s;remember(clock s)as fuel eqn:Clock;revert s Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t fs node level sp Site Loop Time Cursor.
destruct(classic(branch_chain_end kinds node level len))as[Done|NotDone].
- exists s,[],node,level,sp;split;[exact Site|split;[exact Loop|split;[exact Cursor|split;[exact Done|split;[cbn;lia|split;[lia|split;[constructor|auto]]]]]]].
- assert(Nz:node<>n2w 0)by(intro Eq;apply NotDone;left;exact Eq).
assert(Kind:kinds node=branch_block)by(destruct(decide(kinds node=branch_block))as[X|X];[exact X|exfalso;apply NotDone;right;left;exact X]).
destruct Cursor as(Live & N & Lv & Fit & Go & Top & K & Len & Sp & Stack & Pool & T & Frames & Buf).
destruct Live as[Bad|In];[contradiction|].
assert(Less:w2n level<w2n len).
{ destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[exfalso;apply NotDone;right;right;rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity|lia]. }
pose proof(evaluate_clock _ _ _ _ Loop)as Bound.
destruct(delete_concat_arenas start s erase_loop lower M B Prior Saved(proj1 delete_concat_sites)Site ltac:(lia))as(base & fp & scratch & (Heap & Fp & S) & _ & BaseCap & FpLow & SpLow & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
destruct(proper_branch_iteration start s t h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site Pool In Kind Nz Buf T Low N K Len Lv Less Go Sp ltac:(lia)Top Stack Frames Loop Time)as(mid & j & q & Hit & Tail & Drop & Sum & Fits & _ & Edge & Nd & Lev & On & Tp & Key & Size & Scr & St & P & Table & Fr & KeyB).
set(frame:=saved_branch q node(n2w j)).
assert(Next:saved_branch_cursor mid h hp live kinds hdr key len(frame::fs)(slot_at(memory s)node j)(level+n2w 1)%w q)by(repeat first[assumption|split]).
destruct(IH (clock mid) Drop mid eq_refl t (frame::fs) _ _ q Hit Tail Time Next)as(u & extra & n & l & sp2 & At & End & Final & Stop & Gain & Down & Branches & _).
exists u,(extra++[frame]),n,l,sp2;split;[exact At|split;[exact End|split;[rewrite <-List.app_assoc;exact Final|split;[exact Stop|split;[rewrite List.length_app,Nat2N.inj_add;cbn;lia|split;[lia|split;[apply List.Forall_app;split;[exact Branches|constructor;[exact I|constructor]]|destruct extra;discriminate]]]]]]].
Qed.
End Qza4e.

Module Qza4f.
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
Import Qza34 Qza35 Qza4b Qza32 Qz35a.
Theorem patch_saved_branch {F}(s t:state 64 F) h hp live kinds hdr low q node idx r fs:
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->live_child live r ->
w2n idx<16 ->sponge_block_table s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->
saved_stack_at s low(saved_branch q node idx::fs) ->has_word s top_key q ->has_word s(strlit "fnode")node ->has_word s(strlit "res")r ->
evaluate(delete_child_store,s)=(None,t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\saved_stack_at t low(saved_branch q node idx::fs) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
locals t=locals s /\globals t=globals s /\memory t(slot_address node(w2n idx))=panSem.Word r /\
(forall a,a<>slot_address node(w2n idx) ->memory t a=memory s a).
Proof.
intros Pool In Kind Valid Small Table Low Floor Stack Top Node R Run.
pose proof Stack as(_ & _ & _ & Words & _).
assert(Slot:memory s(q+n2w 32)%w=panSem.Word idx)by(apply(Words 32 idx);cbn;tauto).
assert(Dom:memaddrs s(q+n2w 32)%w).
{ destruct(classical_dec(memaddrs s(q+n2w 32)%w))as[D|D];[exact D|].
assert(Off:eval s saved_slot=None).
{ unfold saved_slot;cbn[eval];rewrite(increment_eval _ _ _ _ Top);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold delete_child_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(A:eval s delete_child_addr=None)by(unfold delete_child_addr;cbn[eval extra.OPT_MMAP];rewrite Node,Off;reflexivity).
rewrite A in Run;discriminate. }
assert(A:eval s delete_child_addr=Some(ValWord(slot_address node(w2n idx)))).
{ unfold delete_child_addr;cbn[eval extra.OPT_MMAP];rewrite Node,(saved_slot_eval _ _ _ Top Dom Slot).
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node(w2n idx)))).
unfold slot_address;rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;reflexivity. }
destruct(pool_branch_attachment s t h hp live kinds node(w2n idx)r delete_child_addr(Var Local(strlit "res")) Pool In Kind Small Valid A R Run)as(P & Buf).
destruct(stored_word s t delete_child_addr(Var Local(strlit "res"))(slot_address node(w2n idx))r A R Run)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
pose proof(Above node In)as Base.
assert(Range:w2n(slot_address node(w2n idx))=w2n node+32+w2n idx*8)by(unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
split;[exact P|split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ B;apply Away;intros ->;lia]|split;[apply(saved_stack_frame s t low _ Stack);intros a H;apply Away;intros ->;lia|exact(conj Buf(conj L(conj G(conj Cell Away))))]]].
Qed.
End Qza4f.

Module Qza50.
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
Import alignment.
Import Qz9b2 Qza28.
Lemma growing_split_buffer {F}(s t:state 64 F)h hp next live kinds key len p res:
aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->split_buffer s h hp live kinds key len ->
split_buffer t h next live kinds key len.
Proof.
intros Al Grow E Frame ((Data & Apart) & Low);split;[split;[|exact Apart]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(S:nibble_slice t key len(w2n hp)).
{ apply(frame_key_slice s t p res key len(w2n hp)(fun a=>w2n hp<w2n a+8) E Slice).
- intros a Miss;apply Frame;lia.
- intros a Cell Bad;pose proof(nibble_word_extent key len hp a Al(proj1 Slice)Cell);lia. }
destruct S as(Fit & Bytes);split;[lia|exact Bytes].
Qed.
End Qza50.

Module Qza51.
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
Import Qza3b Qz361 Qza3d Qz9d Qz9f Qza3e.
Import Qza3f Qza50.
Theorem installed_borrowed_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz1e.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s |+ (strlit "nib",ValWord hp)) /\split_path_pool mid h next live kinds /\
sponge_block_table mid hdr /\split_buffer mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=leave_local s last(strlit "nib") /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h next live kinds k l).
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(path_code _ _(proj1 M)_ _ Site)as C.
destruct(collapse_nibble_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp0 & fp & sp & Ptr & Ord).
pose proof Pool as(out & dst & sec & H & _);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as <-.
destruct(binding_byte_prefix _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid & last & Prefix & Hit & Tail & End & vs & pc & ls & rt & val & z & [= <-] & L & Alloc & Byte).
destruct(collapse_byte_prefix_frame s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P & T & B & High & Below).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C Ptr Ord L Alloc)as(-> & Room & _).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:has_word entry(strlit "nib")hp)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia) Byte)as(Loc & _).
pose proof Ord as(_ & _ & _ & _ & _ & Al & _).
assert(Keep:forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h(heap_next hp(n2w 8))live kinds k l).
{ intros k l Borrow;change(w2n hp+8<=w2n(heap_next hp(n2w 8)))in Room.
exact(growing_split_buffer s(leave_local s mid(strlit "nib"))h hp(heap_next hp(n2w 8))live kinds k l _ _ Al ltac:(lia)Prefix Below Borrow). }
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below(conj End Keep))))) )]]].
Qed.
End Qza51.

Module Qza52.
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
Import Qz996 Qz34a Qz995 Qz361 Qz389.
Theorem split_allocated_extension {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp extension_block in let next:=heap_next hp(n2w 56)in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(extension_constructor_graph start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run) as(New & Post).
destruct(new_extension_fields s t nib len child ret C Ni Ln Ch Run) as(n & Val & _ & K & L & _);rewrite(proj1 Fresh) in Val;injection Val as <-.
split;[exact(proj1 Fresh)|split;[|intros;eapply fresh_split_buffer;eassumption]].
apply(Qz9b9.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
End Qza52.

Module Qza53.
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
Theorem tail_retained_leaf {F}(start s t:state 64 F) h hp live kinds x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp leaf_block.
Proof.
intros args p M B At Pool Buf X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Args:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")sizew).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N & Len & Ptr & Size).
destruct(split_allocated_leaf start entry u h hp live kinds nib len ptr sizew ret M B Site Pool Buf N Len Ptr Size Run)as(R & P & Buf1).
rewrite End;split;[exact R|eapply retained_fresh_root;[exact Pool|exact P|exact Buf1]].
Qed.
Theorem tail_retained_extension {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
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
destruct(split_allocated_extension start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
rewrite End;split;[exact R|eapply retained_fresh_root;[exact Pool|exact P|exact Buf1]].
Qed.
End Qza53.

Module Qza54.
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
Import Qz363 Qza40 Qza3f Qz361.
Import Qza33 Qza53.
Theorem retained_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block) \/
(kinds child<>branch_block /\reached Qz1e.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz1e.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(ext:=call)in *;change q with collapse_concat in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
left;split;[exact Kind|eapply(tail_retained_extension start s u h hp live kinds (named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End Qza54.

Module Qza55.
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
Import Qz995 Qz363 Qz361 Qz312 Qza2c Qza40.
Import Qza42 Qza53 Qza33.
Theorem retained_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp(kinds child).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz1e.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(leaf:=call)in *;set(ext:=q)in * end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?v;?n],_)=_=>rewrite Kind;exact(tail_retained_leaf start s u h hp live kinds x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(returning_tail_data s t _ _ ret E)as(vs & pc & ls & rt & u & Args & _).
change(extra.OPT_MMAP(eval s)[named "cat";collapse_path_sum;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;cbn[stored_edges]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>rewrite Kind;exact(tail_retained_extension start s t h hp live kinds x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Edges Cat Sum Read E)end.
Qed.
End Qza55.

Module Qza56.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza2a Qza2d Qz35d Qz360 Qz1d0 Qz312 Qza2e.
Import Qz361 Qza42.
Import Qza29 Qza55 Qza33 Qza50 Qza25.
Theorem retained_collapse_concat {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")seg ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_concat,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s collapse_child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")(n2w 1) /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "child")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en collapse_child_len=Some(ValWord bl)).
{ unfold collapse_child_len;cbn[eval];rewrite(increment_eval en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(retained_cat_constructor start en last h(heap_next hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(R & Result).
pose proof(evaluate_clock _ _ _ _ Cat)as StartClock.
destruct(delete_concat_arenas start entry _ lower M B Prior Saved(proj2 delete_concat_sites)Site ltac:(lia))as(base & fp & sp & Ptrs & Order).
pose proof Pool as(_ & _ & _ & Hp & _);pose proof(proj1 Ptrs)as Hp0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
destruct Order as(_ & Cap & _ & _ & _ & Align & _).
assert(Grow:w2n hp<=w2n(heap_next hp(n2w 1+bl)%w)).
{ destruct New as((Dat & _) & _);destruct Dat as[Zero|(Fit & _)];[|lia].
exfalso;pose proof(proj1(separated_nibble_data s h hp live kinds key bl Buf))as LenFit.
rewrite <-Sum in Zero;apply(f_equal (@w2n 64))in Zero;rewrite w2n_n2w,N.mod_small in Zero;change(w2n(n2w 1:word 64))with 1 in *;change(w2n(n2w 0:word 64))with 0 in *;[lia|change(1+w2n bl<18446744073709551616);unfold scratchStart in Cap;destruct LenFit;lia]. }
exists(heap_next hp(n2w 1+bl)%w);split;[exact R|].
apply(retained_root_prefix s en _ h hp(heap_next hp(n2w 1+bl)%w)live kinds _ _);[|exact Result].
intros k l H;exact(growing_split_buffer entry z h hp(heap_next hp(n2w 1+bl)%w)live kinds k l _ _ Align Grow Cat Below H).
Qed.
End Qza56.

Module Qza57.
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
Import Qz2ac Qza3a Qza3f Qza41 Qza43.
Import Qza33 Qza51 Qza54 Qza56.
Theorem retained_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\path_block k /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(collapse_selected_allocation _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At) Pool In Kind Node Id Small At E)as(child & en & last & Member & Non & NotHash & -> & Site & Run & End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(I:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(installed_borrowed_nibble start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)
as(mid & final & Choice & Tail & Loc & P & T & Buf & High & Below & Finish & Preserve).
assert(Args:has_word mid(strlit "nib")hp /\has_word mid(strlit "child")child /\has_word mid(strlit "ck")(trie_block_tag(kinds child)))by(unfold has_word;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N & Ch & K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r k,retained_path_root mid final h(heap_next hp(n2w 8))live kinds r k ->retained_path_root s t h hp live kinds r k).
{ intros r k H;rewrite End,Finish;apply(retained_root_prefix s mid _ h hp(heap_next hp(n2w 8))live kinds r k);[exact Preserve|exact H]. }
destruct(retained_node_selection start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)
as[(_ & R & H)|(NotBranch & Hit & Cat)].
- exists(heap_next hp(n2w 8)),extension_block;split;[exact R|split;[right;reflexivity|exact(Lift _ _ H)]].
- assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block in *;intuition congruence).
destruct(retained_collapse_concat start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r & R & H).
exists r,(kinds child);exact(conj R(conj Path(Lift _ _ H))).
Qed.
End Qza57.

Module Qza58.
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

Import Qz367 Qz891 Qz35d.

Import Qz366 Qz364 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qz389 Qza31 Qza44 Qza57 Qza33 Qza53 Qza2c Qza30 Qz338 Qz9a.
Lemma empty_split_buffer {F}(s:state 64 F)h hp live kinds key:split_buffer s h hp live kinds key(n2w 0).
Proof. split;[split;[left;reflexivity|]|];intros a(j & Bound & _);change(j<0)in Bound;lia. Qed.
Theorem collapse_return_cases {F}(start s t:state 64 F) h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start collapse_cases s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_cases,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\
sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low N Id Small E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
let body:=eval hnf in collapse_cases in change(reached Qz1e.entry_call start body s)in At;change(evaluate(body,s)=(Some(panSem.Return ret),t))in E.
destruct(scoped_optional_exit _ _ _ _ _ _ _ _ At eq_refl E)as[(Zero & Leaf)|(More & Rest)].
- pose proof(returning_mpt_guard_false _ _ _ s t ret C Leaf)as G.
pose proof(reached_skipped_guard _ _ _ _ _ _ Zero G)as Site.
apply after_mpt_guard in Leaf;[|exact C].
pose proof(empty_split_buffer s h hp live kinds node)as Empty.
lazymatch type of Leaf with evaluate(panLang.Call None _ [?x;?y;?p;?l],_)=_=>destruct(tail_returning_leaf start s t h hp live kinds hdr x y p l node(n2w 0)ret M B Site Pool Empty Low Table N eq_refl Leaf)as(R & _ & T & High);
destruct(tail_retained_leaf start s t h hp live kinds x y p l node(n2w 0)ret M B Site Pool Empty N eq_refl Leaf)as(_ & Root)end.
exists hp,leaf_block;split;[exact R|split;[right;left;reflexivity|exact(conj Root(conj T High))]].
- destruct(scoped_optional_exit _ _ _ _ _ _ _ _ More eq_refl Rest)as[(Hit & One)|(_ & Last)].
+ destruct(returning_single_child start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r & R & _ & T & High).
destruct(retained_single_child start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r2 & k & R2 & Path & Root).
rewrite R in R2;injection R2 as <-;exists r,k;exact(conj R(conj(or_intror Path)(conj Root(conj T High)))).
+ destruct(encoding_return s t (Var Local(strlit "node"))node ret N Last)as(-> & ->).
exists node,branch_block;split;[reflexivity|split;[left;reflexivity|split;[|split;[exact Table|intros;reflexivity]]]].
exists hp,live,kinds;split;[exact Pool|split;[exact In|split;[exact Kind|auto]]].
Qed.
End Qza58.

Module Qza59.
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

Import Qz56 Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qza58 Qza33.
Theorem returning_branch_scan {F}(start s t:state 64 F)h hp live kinds hdr node ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn__collapse_branch)s ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Base Prior Saved At Node Pool In Kind Table Low E Time;pose proof(path_code _ _(proj1 M)_ _ At)as C.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in *;change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) E)as(mid & Scan & Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:has_word entry(strlit "node")node /\has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "idx")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne & I & J);assert(I0:idx_bounded entry)by(exists 0;split;[lia|exact J]).
destruct(collapse_scan_idx entry mid 0 ltac:(lia) I I0 Scan)as(j & Bound & Jm).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & End & _).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite(framed_sound(strlit "node")collapse_scan eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl & last & Read & _ & Site & Run & ->).
set(u:=set_var(strlit "vl")vl mid)in *.
assert(Loc:has_word u(strlit "node")node /\has_word u(strlit "idx")(n2w j))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N & Id).
destruct(split_read_frame s u h hp live kinds Mem G Dom End)as(P & Buf).
assert(T:sponge_block_table u hdr)by(apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
destruct(collapse_return_cases start u last h hp live kinds hdr node j ret lower M Base Prior Saved Site (P Pool) In Kind T Low N Id Bound Run Time)as(r & k & R & K & Result & Final & High).
exists r,k;split;[exact R|split;[exact K|split;[eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result]|split;[exact Final|]]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qza59.

Module Qza5a.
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
Import Qza47.
Import Qza59 Qza33.
Theorem returning_branch_call {F}(start s t:state 64 F)h hp live kinds hdr node arg lower:
let call:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[arg] in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start call s ->eval s arg=Some(ValWord node) ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(call,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\(forall key w,key<>strlit "res" ->has_word s key w ->has_word t key w).
Proof.
intros call M Base Prior Saved At N Pool In Kind Table Low E Time;pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[arg]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
rewrite N in Args;injection Args as <-.
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some
([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_branch_scan start entry z h hp live kinds hdr node rv lower M Base Prior Saved Site En Pool In Kind Table Low Run Time)as(r & k & -> & K & Result & T & High).
exists r,k;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact K|split;[exact Result|split;[exact T|split;[exact High|]]]]].
intros key w Ne V;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qza5a.

Module Qza5b.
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
Import Qza34 Qza35 Qza4b Qza32 Qza4f Qza33 Qza5a Qz7c Qz35a Qz64.
Lemma returning_branch_guard {F}(s:state 64 F)q w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word(n2w 3) ->eval s frame_kind_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros T Cell G;unfold frame_kind_guard in G;set(e:=panLang.Load One(increment top_key(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R)in G;injection G as <-;reflexivity.
Qed.
Theorem saved_branch_unwind_step {F}(start s t:state 64 F)h hp live kinds hdr low q node idx child fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_unwind s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->live_child live child ->w2n idx<16 ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->scratchStart<=low ->saved_stack_at s low(saved_branch q node idx::fs) ->
has_word s top_key q ->has_word s(strlit "res")child ->evaluate(erase_unwind,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\
sponge_block_table t hdr /\has_word t top_key(saved_top fs) /\saved_stack_at t low fs.
Proof.
intros M B Prior Saved At Pool In Kind Valid Id Table Low Bound Scratch Stack Top Res E Time.
pose proof Stack as(_ & _ & _ & Words & _);rewrite unwind_code in At,E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & Site & Body & ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top Cell Read)as ->.
set(en:=set_var(strlit "fnode")(ValWord node)s)in *.
assert(Args:has_word en top_key q /\has_word en(strlit "fnode")node /\has_word en(strlit "res")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te & N & R);destruct(seq_done _ _ _ _ Body)as(mid & Finish & Pop).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_branch_guard en q w Te(Words 16(n2w 3)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
change(evaluate(branch_finish,en)=(None,mid))in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Store & Call).
pose proof(reached_child _ _ _ _ _ _ Arm(seq_right_run _ _ _ _ Store))as Hit.
destruct(patch_saved_branch en u h hp live kinds hdr low q node idx child fs Pool In Kind Valid Id Table Low Bound Stack Te N R Store)
as(P & T & St & Buff & Loc & Gl & Slot & Away).
assert(Nu:has_word u(strlit "fnode")node /\has_word u top_key q)by(unfold has_word;rewrite Loc;auto).
destruct Nu as(Fn & Tu);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(returning_branch_call start u mid h hp live kinds hdr node(named "fnode")lower M B Prior Saved Hit Fn P In Kind T Low Call ltac:(lia))
as(r & k & Rm & Path & Root & Tm & High & Stay).
assert(Sm:saved_stack_at mid low(saved_branch q node idx::fs))by(apply(saved_stack_frame u mid _ _ St);intros;apply High;lia).
destruct(pop_saved_trie_frame mid z low(saved_branch q node idx)fs r Sm (Stay top_key q ltac:(discriminate)Tu) Rm Pop)as(Tz & Rz & Sz & Mem & Globals).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom & _ & Be & _).
assert(Result:retained_path_root s z h hp live kinds r k).
{ destruct Root as(nh & more & ks & Pm & Member & K & Old & Buf).
destruct(split_read_frame mid z h nh more ks Mem Globals Dom Be)as(Pz & Bz).
exists nh,more,ks;split;[exact(Pz Pm)|split;[exact Member|split;[exact K|split;[exact Old|intros;apply Bz,Buf,Buff;assumption]]]]. }
assert(Tab:sponge_block_table z hdr)by(apply(sponge_block_table_frame mid z hdr hdr Tm(N.le_refl _));[rewrite Globals;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
exists r,k;split;[apply leave_word;[discriminate|exact Rz]|split;[exact Path|split;[exact Result|split;[exact Tab|split;[apply leave_word;[discriminate|exact Tz]|exact Sz]]]]].
Qed.
End Qza5b.

Module Qza5c.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz922 Qz6f8 Qz8ad.
Import Qz35c.
Import Qz93f.
Import Qz7c.
Definition delete_unwind_observer(p:prog 64):bool:=match p with
|While _ (Dec k _ _ _) => bool_decide(k=strlit "fnode")
|_=>false end.


Example delete_unwind_excludes_writers:forallb(excluded_entry delete_unwind_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_unwind_excludes_initializers:forallb(excluded_entry delete_unwind_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_unwind_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->saved_pair_words Qz1e.entry_call s lower ->
reached Qz1e.entry_call s (While stack_guard erase_unwind) u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena delete_unwind_observer s u (While stack_guard erase_unwind) lower delete_unwind_excludes_writers delete_unwind_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qza5c.

Module Qza5d.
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
Import Qza34 Qza35 Qza5b Qza5c Qza4e Qz7c.
Definition saved_unwind_inputs {F}(s:state 64 F)h hdr low fs:=
exists hp live kinds r,split_path_pool s h hp live kinds /\sponge_block_table s hdr /\
live_child live r /\(r=n2w 0 \/kinds r<>hashed_block) /\has_word s(strlit "res")r /\has_word s top_key(saved_top fs) /\
saved_stack_at s low fs /\List.Forall(saved_frame_data s h hp live kinds)fs.
Theorem unwind_branch_chain {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall extra fs s t,List.Forall is_saved_branch extra ->saved_unwind_inputs s h hdr low(extra++fs) ->
reached Qz1e.entry_call start(While stack_guard erase_unwind)s ->evaluate(While stack_guard erase_unwind,s)=(None,t) ->lower<=clock t ->
exists u,saved_unwind_inputs u h hdr low fs /\reached Qz1e.entry_call start(While stack_guard erase_unwind)u /\
evaluate(While stack_guard erase_unwind,u)=(None,t) /\clock u<=clock s.
Proof.
intros M B Prior Saved Low Floor extra;induction extra as[|f rest IH];intros fs s t Branches Inputs At E Time.
- exists s;split;[exact Inputs|split;[exact At|split;[exact E|lia]]].
- inversion Branches as[|? ? Is Tail];subst;destruct f as[q node seg len|q node idx];[contradiction|].
destruct Inputs as(hp & live & kinds & child & Pool & T & Valid & _ & R & Top & Stack & Frames).
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In & Kind & Small).
pose proof Stack as((Lo & Nz & _) & _).
change(has_word s top_key q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s stack_guard=Some(ValWord(n2w 1))).
{ cbn[stack_guard run_guard eval];rewrite Top;cbn[saved_top saved_address ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(delete_unwind_arenas start s lower M B Prior Saved At ltac:(lia))as(base & fp & sp & (Heap & _) & _ & Cap & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_unwind,dec_clock s))as[[o|]mid]eqn:Row.
+ pose proof(byte_flow_sound erase_unwind eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
+ assert(Site:reached Qz1e.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz1e.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
destruct(saved_branch_unwind_step start(dec_clock s)mid h hp live kinds hdr low q node idx child(rest++fs)lower M B Prior Saved Site Pool In Kind Valid Small T Low ltac:(lia)Floor Stack Top R Row ltac:(lia))as(r & k & Out & Tags & Root & T2 & Parent & St).
destruct(retained_stack_data (dec_clock s)mid h hp live kinds r k(rest++fs) Root Rem)as(nh & more & ks & P & L & Tag & Fr).
assert(Ready:saved_unwind_inputs mid h hdr low(rest++fs)).
{ exists nh,more,ks,r;split;[exact P|split;[exact T2|split;[right;exact L|split;[right;rewrite Tag;destruct Tags as[->|[->| ->]];discriminate|exact(conj Out(conj Parent(conj St Fr)))]]]]. }
destruct(IH fs mid t Tail Ready Next E Time)as(u & Final & Reached & End & Cu).
pose proof(evaluate_clock _ _ _ _ Row)as Cr;change(clock mid<=clock s-1)in Cr.
exists u;split;[exact Final|split;[exact Reached|split;[exact End|lia]]].
Qed.
End Qza5d.

Module Qza5e.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Theorem nested_leaf_delete_row {F}(s t:state 64 F) h hp live kinds node hdr top:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s top_key top ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
(has_word t(strlit "res")node \/has_word t(strlit "res")(n2w 0)) /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Low Table E.
destruct(normal_delete_row_dispatch s s t node C (reached_root _ _) N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
rewrite Tag in K;pose proof(branch_guard u _ (n2w 1)(n2w 1)K)as Test;let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;rewrite(take_true _ _ _ _ Test)in Run.
pose proof(path_code _ _ C _ _ Site)as Cu.
pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl u z None Cu Run)as Obs.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
pose proof(f_equal fst Obs:memory z=memory u)as Mem;pose proof(f_equal snd Obs:globals z=globals u)as G.
pose proof(Keep(strlit "node")node ltac:(discriminate) ltac:(discriminate) N)as Nu.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
split.
- destruct(leaf_delete_value u z node Cu Nu Run)as[R|R];[left|right];apply leave_word;[discriminate|exact R|discriminate|exact R].
- split;[exact(proj1(split_read_frame u z h hp live kinds Mem G Dom End)Pu)|split].
+ change(sponge_block_table z hdr);apply(sponge_block_table_frame u z hdr hdr Tu(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
+ split;[apply leave_word;[discriminate|unfold has_word;rewrite(framed_sound(strlit "go")delete_leaf_arm eq_refl _ _ _ Run I);exact Off]|split].
* apply leave_word;[discriminate|unfold has_word;rewrite(framed_sound top_key delete_leaf_arm eq_refl _ _ _ Run I);exact(Keep top_key top ltac:(discriminate) ltac:(discriminate) Top)].
* split;[intros k l B;exact(proj2(split_read_frame u z h hp live kinds Mem G Dom End)k l(Buf k l B))|].
intros a High;change(memory z a=memory s a);rewrite Mem.
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qza5e.

Module Qza5f.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.
Theorem terminal_empty_branch_row {F}(s t:state 64 F) h hp live kinds node hdr top len:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->theWord(memory s node)=n2w 3 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Lev Len Empty Low Table E.
destruct(normal_delete_row_dispatch s s t node C (reached_root _ _) N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(EmptyU:memory u(node+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Away;[exact Empty| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate. }
pose proof(terminal_empty_branch_arm u z node len (Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)EmptyU Run)as ->.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Pu|split;[exact Tu|]]].
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off]|split].
- apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Keep top_key top ltac:(discriminate)ltac:(discriminate)Top)].
- split;[exact Buf|intros a High;change(memory u a=memory s a)].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qza5f.

Module Qza60.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.
Import Qz5d5 Qza4a Qza46.
Theorem returning_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1e.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)as Nu.
destruct(returning_terminal_branch start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r & Res & Own & T & High).
destruct(terminal_value_exit _ start u z h hp live kinds hdr node len Hit Pu In Kind Low Tu Nu Lv Ln NonU Run)as(a & _ & Call & Loc & _).
destruct(assignment_call _ _ _ _ _ Call)as(args & pc & ls & rt & rv & last & _ & _ & _ & Ez).
assert(Stay:forall k v,k<>strlit "res" ->has_word u k v ->has_word z k v).
{ intros k v Ne H;rewrite Ez;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
exists r;split;[apply leave_word;[discriminate|exact Res]|split;[exact Own|split;[exact T|split]]].
- apply leave_word;[discriminate|apply Stay;[discriminate|exact Off]].
- split;[apply leave_word;[discriminate|apply Stay;[discriminate|exact(Keep top_key top ltac:(discriminate)ltac:(discriminate)Top)]]|].
intros addr Up;change(memory z addr=memory s addr);rewrite High by exact Up.
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qza60.

Module Qza61.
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
Import Qza44 Qza49 Qza38.
Import Qza57 Qza33.
Theorem retained_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
destruct(terminal_branch_collapse _ start s t h hp live kinds hdr node len (path_code _ _(proj1 M)_ _ At) At Pool In K Low Table N Lv Len Non E)
as[(R & P & T & Buf & Frame)|(u & last & j & ret & Hit & Run & Small & Id & Node & P & T & Buf & Frame & End)].
- exists node,branch_block;split;[exact R|split;[left;reflexivity|]].
exists hp,live,kinds;split;[exact P|split;[exact In|split;[exact K|split;[auto|exact Buf]]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(retained_single_child start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r & k & -> & Path & Result).
exists r,k;rewrite End;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[right;exact Path|]].
eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End Qza61.

Module Qza62.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.
Import Qz5d5 Qza4a Qza46.
Import Qz9ab Qza61 Qza33.
Theorem retained_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1e.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)as Nu.
destruct(retained_terminal_branch start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r & k & R & Kinds & Result).
exists r,k;split;[apply leave_word;[discriminate|exact R]|split;[exact Kinds|]].
eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End Qza62.

Module Qza63.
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
Import Qza4e Qza5d Qza34 Qza35 Qza4b Qz9fd Qza5e Qza5f Qza60 Qza62.
Lemma same_pool_unwind_inputs {F}(s t:state 64 F)h hp live kinds hdr low fs r:
saved_stack_at s low fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
split_path_pool t h hp live kinds ->sponge_block_table t hdr ->live_child live r ->(r=n2w 0 \/kinds r<>hashed_block) ->
has_word t(strlit "res")r ->has_word t top_key(saved_top fs) ->(forall a,low<=w2n a ->memory t a=memory s a) ->
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) ->
saved_unwind_inputs t h hdr low fs.
Proof.
intros St F0 P T V K R Top High Buf;exists hp,live,kinds,r;split;[exact P|split;[exact T|split;[exact V|split;[exact K|split;[exact R|split;[exact Top|split;[exact(saved_stack_frame s t low fs St High)|]]]]]]].
eapply List.Forall_impl;[|exact F0];intros f Data;destruct f;cbn[saved_frame_data]in *;intuition.
Qed.
Theorem nonextension_chain_row {F}(start s t:state 64 F)h hp live kinds hdr key len fs node lev sp lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n hdr<=w2n h ->w2n hp<=w2n sp ->w2n hp<=scratchStart ->scratchStart<=w2n sp ->
reached Qz1e.entry_call start erase_step s ->saved_branch_cursor s h hp live kinds hdr key len fs node lev sp ->
branch_chain_end kinds node lev len ->(node<>n2w 0 ->kinds node<>extension_block) ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs.
Proof.
intros M B Prior Saved Low Floor Cap Scratch At (Live & N & Lv & Fit & Go & Top & K & Len & Sp & St & P & T & Frames & Buf) End Other E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(node=n2w 0))as[->|Nz].
- pose proof(null_delete_row s t N E)as ->.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
exists hp,live,kinds,(n2w 0);split;[exact P|split;[exact T|split;[left;reflexivity|split;[left;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top|exact(conj St Frames)]]]]]].
- destruct Live as[Z|In];[contradiction|].
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag.
specialize(Other Nz);destruct(kinds node)eqn:Kind;[exfalso;apply(normal_delete_row_tag s t node C N Nz E);exact Tag| |contradiction|].
+ destruct(nested_leaf_delete_row s t h hp live kinds node hdr(saved_top fs) C P In Kind Nz Tag N Top Low T E)
as(Result & Pt & Tt & Off & TopT & Bf & High);split;[exact Off|].
assert(Lift:forall r,live_child live r ->(r=n2w 0 \/kinds r<>hashed_block) ->has_word t(strlit "res")r ->saved_unwind_inputs t h hdr(w2n sp)fs)by(intros r V V0 R;apply(same_pool_unwind_inputs s t h hp live kinds hdr(w2n sp)fs r St Frames Pt Tt V V0 R TopT);[intros;apply High;lia|exact Bf]).
destruct Result as[R|R];[apply(Lift node);[right;exact In|right;rewrite Kind;discriminate|exact R]|apply(Lift(n2w 0));[left;reflexivity|left;reflexivity|exact R]].
+ destruct End as[Z|[Ne|Eq]];[contradiction|congruence|subst lev].
destruct(decide(memory s(node+n2w 168)%w=panSem.Word(n2w 0)))as[Empty|Value].
* destruct(terminal_empty_branch_row s t h hp live kinds node hdr(saved_top fs)len C P In Kind Nz Tag N Top Lv Len Empty Low T E)as(R & Pt & Tt & Off & TopT & Bf & High).
assert(NotHash:kinds node<>hashed_block)by(rewrite Kind;discriminate).
split;[exact Off|apply(same_pool_unwind_inputs s t h hp live kinds hdr(w2n sp)fs node St Frames Pt Tt (or_intror In)(or_intror NotHash) R TopT);[intros;apply High;lia|exact Bf]].
* destruct(returning_terminal_row start s t h hp live kinds node hdr(saved_top fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r & R & _ & Tt & Off & TopT & High).
destruct(retained_terminal_row start s t h hp live kinds node hdr(saved_top fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r2 & k & R2 & Tags & Root).
unfold has_word in R2;rewrite R in R2;injection R2 as <-.
destruct(retained_stack_data s t h hp live kinds r k fs Root Frames)as(nh & more & ks & Pt & Member & Rt & Fr).
split;[exact Off|exists nh,more,ks,r;split;[exact Pt|split;[exact Tt|split;[right;exact Member|split;[right;rewrite Rt;destruct Tags as[->|[->| ->]];discriminate|split;[exact R|split;[exact TopT|split;[apply(saved_stack_frame s t _ _ St);intros;apply High;lia|exact Fr]]]]]]]].
Qed.
End Qza63.

Module Qza64.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza25.
Import Qza50 Qza29 Qz35d.
Theorem installed_concat_buffers {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(function_body guestFn_nibbles_concat)s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next live kinds k l.
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time k l Borrow.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(delete_concat_arenas start s _ lower M B Prior Saved (proj2 delete_concat_sites)At ltac:(lia))as(base & fp & sp & Pointers & Order).
pose proof P as(_ & _ & _ & H & _);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as <-.
destruct(separated_nibble_data s h hp live kinds a al A)as(LA & NA);destruct(separated_nibble_data s h hp live kinds b bl D)as(LB & NB).
assert(Fit:w2n al+w2n bl+32<dimword 64)by(destruct Order as(_ & Cap & _);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia).
assert(Aw:has_word s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact La).
assert(Bw:has_word s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Lb).
destruct(concat_frame s t hp fp sp (w2n al)(w2n bl)v(path_code _ _(proj1 M)_ _ At)Pointers Order Aw Bw Fit Run)as(_ & _ & _ & Room & Around).
destruct Order as(_ & _ & _ & _ & _ & Al & _).
apply(growing_split_buffer s t h hp (heap_next hp(n2w(w2n al+w2n bl))) live kinds k l _ _ Al ltac:(lia) Run);[intros;apply Around;left;assumption|exact Borrow].
Qed.
End Qza64.

Module Qza65.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz35d Qz360 Qza2c Qz6e3 Qz312.
Import Qz1d0 Qza2d Qza40 Qz995 Qz363.
Import Qza53 Qza33.
Theorem retained_leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->has_word s(strlit "ck")(n2w 1) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp leaf_block.
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 1))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:has_word en(strlit "cat")cat)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:has_word en(strlit "cl")(al+bl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _ [?x;?y;?p;?n],_)=_=>exact(tail_retained_leaf start en last h hp live kinds x y p n cat(al+bl)%w ret M B Called Pool Buf Ptr Ln Choose)end.
Qed.
Theorem retained_extension_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->live child ->kinds child=extension_block ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block.
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 2))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
assert(Vals:has_word en(strlit "cat")cat /\has_word en(strlit "cl")(al+bl)%w /\has_word en(strlit "nc")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1 & Length & Ch).
unfold ext in Run;destruct(returning_tail_data en u _ _ ret Run)as(vs & pc & ls & rt & z & Args & _).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;change(live_child live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_retained_extension start en u h hp live kinds x y z cat(al+bl)%w grand ret M B Hit Pool Buf Edges Cat1 Length Field Run)end.
Qed.
End Qza65.

Module Qza66.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza2a Qza2d Qz35d Qz360 Qz1d0 Qz312 Qza2e.
Import Qza33 Qza64 Qza65.
Theorem retained_finish_concat {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
pose proof(installed_concat_buffers start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as Keep.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[E1|E2];[rewrite E1 in Room|rewrite E2 in Room];cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz,Keep.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
exists(heap_next hp(sl+bl)%w).
assert(Lift:retained_path_root en last h(heap_next hp(sl+bl)%w)live kinds (heap_next hp(sl+bl)%w)(kinds child) ->
retained_path_root s (leave_local s last(strlit "cat")) h hp live kinds (heap_next hp(sl+bl)%w)(kinds child)).
{ intros Post;apply(retained_root_prefix s en _ h hp(heap_next hp(sl+bl)%w)live kinds _ _);[exact Keep|exact Post]. }
destruct Kind as[Kind|Kind];rewrite Kind in Ck;cbn[trie_block_tag]in Ck.
- destruct(retained_leaf_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(R & Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
- destruct(retained_extension_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(R & Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
Qed.
End Qza66.

Module Qza67.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qzd4 Qza2f Qz35d Qz360 Qz35e Qz6e3 Qz1d0.
Import Qza66 Qza33 Qza30.
Theorem retained_path_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->path_block(kinds child) ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag.
assert(Cell:gas_cell s child 0=panSem.Word(trie_block_tag(kinds child))).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(trie_block_tag(kinds child))v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(trie_block_tag(kinds child)))s)in *.
assert(Fields:has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(retained_finish_concat start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qza67.

Module Qza68.
Import Qz9c4.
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
Import Qz9bb Qz50 Qz425 Qz9b7.
Import Qz9bc Qz8f3.
Theorem framed_pool_extension_attachment (track:bool) {F}(s t:state 64 F) h hp live kinds hdr node child a rhs:
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->live_child live child ->
(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
eval s a=Some(ValWord(node+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool In Kind Ch Table Low A V E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(store_keeps_bindings _ _ _ _ E)as(_ & G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
pose proof(Above node In)as Lo;pose proof(store_extension_child_graph s t(w2n hp)kinds live node child a rhs ltac:(lia) Blocks Graph In Kind Ch A V E)as Post.
destruct(stored_word s t a rhs _ _ A V E)as(_ & _ & Away).
assert(W:writes_within(node_changed node [48])(memory s)(memory t)).
{ intros addr Outside;apply Away;intros ->;apply Outside;exists 48;cbn;auto. }
assert(Off:forall i,List.In i [48] ->i+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->i<>32 /\i<>40)).
{ intros i [<-|[]];rewrite Kind;cbn;intuition discriminate. }
destruct(pool_node_change s t h hp live kinds node [48] _ Pool In Off E G Post W)as(P & Buf).
split;[exact P|split].
- apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros addr _ Bound;apply Away;intros ->;rewrite frame_slot_offset in Bound by lia;lia.
- split;[exact Buf|intros addr High;apply Away;intros ->;rewrite frame_slot_offset in High by lia;lia].
Qed.
Definition pool_extension_attachment {F} := @framed_pool_extension_attachment true F.
End Qza68.

Module Qza69.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz8f Qzf0 Qz4d Qz359 Qz9a Qzf5 Qz50 Qza68 Qz35e Qz35d Qz64.
Import Qza33.
Theorem retained_branch_finish_body {F}(s t:state 64 F) h hp live kinds hdr node child v:
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->live child ->kinds child=branch_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord node /\retained_path_root s t h hp live kinds node extension_block /\sponge_block_table t hdr /\(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool Parent Kind In Branch NZ Low Table Node Child E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as T;rewrite Branch in T.
assert(Tag:memory s child=panSem.Word(n2w 3))by(destruct(memory s child)as[w];change(w=n2w 3)in T;subst;reflexivity).
assert(G:eval s(Cmp asm.Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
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
assert(G3:eval entry(Cmp asm.Equal (Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1))) by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _) _,_)=_=>pose proof(guarded_return _ p _ entry u v G3 eq_refl Body) as R end.
lazymatch type of R with evaluate(Seq ?p _ ,_)=_=>assert(NR:forall (a b:state 64 F) w,evaluate(p,a)<>(Some(panSem.Return w),b)) by
(intros a b w S;exact(falls_through_sound p eq_refl _ _ _ S)) end.
destruct(seq_return_after _ _ _ _ _ NR R) as (z & Write & Ret).
destruct(pool_extension_attachment entry z h hp live kinds hdr node child (increment(strlit "node")(n2w 48)) (Var Local(strlit "nc")) Pool Parent Kind (or_intror In) Table Low (increment_eval _ _ _ _ Nd) Nc Write)as(P & Tz & Keep & High).
destruct(store_keeps_bindings _ _ _ _ Write)as(Loc & _).
assert(Nz:has_word z(strlit "node")node)by(unfold has_word;rewrite Loc;exact Nd).
destruct(returned_cached_local z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|split;[exists hp,live,kinds;split;[exact P|split;[exact Parent|split;[exact Kind|split;[auto|exact Keep]]]]|exact(conj Tz High)]].
Qed.
End Qza69.

Module Qza6a.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz35d Qz35e Qz368 Qz367.
Lemma null_extension_finish {F}(s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "fnode")node ->has_word s(strlit "res")(n2w 0) ->evaluate(ext_finish,s)=(None,t) ->
has_word t(strlit "res")(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros C N R E.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord(n2w 0))) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [seg|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [sl|] eqn:Len;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Ids:has_word entry(strlit "node")node /\ has_word entry(strlit "nc")(n2w 0) /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as (Nd & Ch & Vl).
destruct(delete_empty_child entry z rv Ch Run)as(-> & Mem & G).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem G)].
Qed.
End Qza6a.

Module Qza6b.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz64 Qz7c Qza6a Qz35a Qz368 Qz91a.
Lemma returning_extension_guard {F}(s:state 64 F) q w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word(n2w 2) ->
eval s frame_kind_guard=Some(ValWord w) ->w=n2w 1.
Proof.
intros T Cell G;unfold frame_kind_guard in G.
set(e:=panLang.Load One(increment top_key(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R)in G;injection G as <-;reflexivity.
Qed.
Lemma null_extension_pop {F}(s t:state 64 F) q parent node seg sl:
code s=guest_table ->has_word s top_key q ->has_word s(strlit "res")(n2w 0) ->
holds(extension_record_words q parent node seg sl)(memory s) ->evaluate(erase_unwind,s)=(None,t) ->
has_word t top_key parent /\has_word t(strlit "res")(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros C Top Res Words E;rewrite unwind_code in E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & z & Read & _ & Tail & ->).
assert(R:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top R Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in *.
destruct(seq_done _ _ _ _ Tail)as(mid & Finish & Pop).
assert(Et:has_word entry top_key q)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Er:has_word entry(strlit "res")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Res).
assert(En:has_word entry(strlit "fnode")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tm:has_word mid top_key q)by(unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Et).
rewrite unwind_branches,evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval entry frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_extension_guard entry q w Et (Words 16(n2w 2)ltac:(cbn;tauto)) G)as ->.
change(evaluate(ext_finish,entry)=(None,mid))in Finish.
destruct(null_extension_finish entry mid node C En Er Finish)as(Rm & Mem & Globals).
destruct(assignment_state _ _ _ _ Pop)as(v & ReadPop & ->).
assert(Parent:memory mid(q+n2w 0)%w=panSem.Word parent)by(rewrite Mem;apply(Words 0 parent);cbn;tauto).
pose proof(frame_load_value mid q 0 parent v Tm Parent ReadPop)as ->.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rm]|exact(conj Mem Globals)].
Qed.
End Qza6b.

Module Qza6c.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz35d Qz360 Qza2c Qz6e3 Qz312.
Import Qz1d0 Qza2d Qza40 Qz995 Qz363.
Theorem extension_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->live child ->kinds child=extension_block ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 2))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
assert(Vals:has_word en(strlit "cat")cat /\has_word en(strlit "cl")(al+bl)%w /\has_word en(strlit "nc")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1 & Length & Ch).
unfold ext in Run;destruct(returning_tail_data en u _ _ ret Run)as(vs & pc & ls & rt & z & Args & _).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;change(live_child live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_returning_extension start en u h hp live kinds hdr x y z cat(al+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat1 Length Field Run)end.
Qed.
End Qza6c.

Module Qza6d.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qza2a Qza2d Qz312 Qza2e.
Import Qzd4 Qza2f Qz360 Qz35e Qz6e3 Qz1d0.
Import Qz367 Qz891 Qz35d.
Import Qz64 Qz7c Qza6a Qz35a Qz368 Qz91a.
Import Qza6b.

Import Qza6c Qza30.
Theorem extension_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->kinds child=extension_block ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In (or_intror Kind) Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(n2w 2) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
destruct(extension_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(V & Own & T & Final).
exists(heap_next hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.

Theorem surviving_extension_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->kinds child=extension_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:gas_cell s child 0=panSem.Word(n2w 2)).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(n2w 2)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 2))s)in *.
assert(Fields:has_word en(strlit "ck")(n2w 2) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(extension_concat_arm start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qza6d.

Module Qza6e.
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
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz93c Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz367 Qz891 Qza30 Qz35d.
Import Qza67 Qza69 Qza33 Qza6d.
Theorem retained_extension_finish_call {F}(start s t:state 64 F) h hp live kinds hdr q parent node seg sl child lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start ext_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live node ->kinds node=extension_block ->live child ->kinds child<>hashed_block ->child<>n2w 0 ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "fnode")node ->has_word s(strlit "res")child ->has_word s top_key q ->holds(extension_record_words q parent node seg sl)(memory s) ->
evaluate(ext_finish,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\path_block k /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf Parent PK In NotHash Nz Cap Low Table N R Top Words E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C;pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Args0.
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord child)) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [path|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [vallen|] eqn:Len;try discriminate Args;injection Args as <-.
pose proof(frame_load_value s q 24 seg path Top (Words 24 seg ltac:(cbn;tauto)) Seg)as ->.
pose proof(frame_load_value s q 32 sl vallen Top (Words 32 sl ltac:(cbn;tauto)) Len)as ->.
assert(Site:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);do 1 eexists;split;[exact Args0|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "nc")child /\has_word entry(strlit "seg")seg /\has_word entry(strlit "sl")sl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(Ch & S & Sl).
assert(Nd:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Out:exists r k,rv=ValWord r /\path_block k /\retained_path_root entry z h hp live kinds r k /\sponge_block_table z hdr /\(forall a,scratchStart<=w2n a ->memory z a=memory s a)).
{ destruct(decide(kinds child=branch_block))as[Branch|Other].
- destruct(retained_branch_finish_body entry z h hp live kinds hdr node child rv Pool Parent PK In Branch Nz Low Table Nd Ch Run)as(V & P & T & H).
exists node,extension_block;split;[exact V|split;[right;reflexivity|split;[exact P|split;[exact T|intros;apply H;lia]]]].
- assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block;intuition congruence).
destruct(retained_path_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In Path Nz Low Table S Sl Ch Run Time)as(r & V & P).
assert(O:exists r0,rv=ValWord r0 /\path_returned_root z h r0 /\sponge_block_table z hdr /\(forall a,scratchStart<=w2n a ->memory z a=memory entry a)).
{ destruct Path as[K|K];[exact(surviving_leaf_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)|exact(surviving_extension_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)]. }
destruct O as(r0 & _ & _ & T & High);exists r,(kinds child);exact(conj V(conj Path(conj P(conj T High)))). }
destruct Out as(r & k & -> & Kind & P & T & Mem).
exists r,k;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Kind(conj P(conj T Mem)))].
Qed.
End Qza6e.

Module Qza6f.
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
Import Qza34 Qza35 Qza4b Qza5d Qza33 Qza6e Qza6b Qz7c Qz35a Qz64.
Theorem saved_extension_unwind_step {F}(start s t:state 64 F)h hdr low q node seg sl fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->reached Qz1e.entry_call start erase_unwind s ->
(forall hp, FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart) ->
saved_unwind_inputs s h hdr low(saved_extension q node seg sl::fs) ->evaluate(erase_unwind,s)=(None,t) ->lower<=clock t ->
saved_unwind_inputs t h hdr low fs.
Proof.
intros M B Prior Saved Low Floor At Limit (hp & live & kinds & child & Pool & T & Valid & Good & R & Top & Stack & Frames) E Time.
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In & Kind & Buf).
pose proof Stack as(_ & _ & _ & Words & _);pose proof(path_code _ _(proj1 M)_ _ At)as C;change(has_word s top_key q)in Top.
destruct(decide(child=n2w 0))as[->|Nz].
- destruct(null_extension_pop s t q(saved_top fs)node seg sl C Top R Words E)as(TopT & Res & Mem & G).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _);destruct(split_read_frame s t h hp live kinds Mem G Dom Be)as(Pt & Bt).
exists hp,live,kinds,(n2w 0);split;[exact(Pt Pool)|split;[apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|split;[left;reflexivity|split;[left;reflexivity|split;[exact Res|split;[exact TopT|split]]]]]].
+ apply(saved_stack_frame s t _ _ (saved_stack_tail s low _ fs Stack));intros;rewrite Mem;reflexivity.
+ eapply List.Forall_impl;[|exact Rem];intros f D;destruct f;cbn[saved_frame_data]in *;intuition.
- destruct Valid as[Bad|Ch];[contradiction|];destruct Good as[Bad|NotHash];[contradiction|].
rewrite unwind_code in At,E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & Site & Body & ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top Cell Read)as ->;set(en:=set_var(strlit "fnode")(ValWord node)s)in *.
assert(Args:has_word en top_key q /\has_word en(strlit "fnode")node /\has_word en(strlit "res")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te & N & Re);destruct(seq_done _ _ _ _ Body)as(mid & Finish & Pop).
assert(Tm:has_word mid top_key q)by(unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Te).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_extension_guard en q w Te(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
pose proof Pool as(_ & _ & _ & Hp & _);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(retained_extension_finish_call start en mid h hp live kinds hdr q(saved_top fs)node seg sl child lower M B Prior Saved Hit Pool Buf In Kind Ch NotHash Nz (Limit hp Hp) Low T N Re Te Words Finish ltac:(lia))as(r & k & Rm & Path & Root & Tab & High).
assert(Sm:saved_stack_at mid low(saved_extension q node seg sl::fs))by(apply(saved_stack_frame s mid _ _ Stack);intros;apply High;lia).
destruct(pop_saved_trie_frame mid z low(saved_extension q node seg sl)fs r Sm Tm Rm Pop)as(Tz & Rz & Sz & Mem & Globals).
destruct(retained_stack_data en mid h hp live kinds r k fs Root Rem)as(nh & more & ks & Pm & Member & K & Fr).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom & _ & Be & _);destruct(split_read_frame mid z h nh more ks Mem Globals Dom Be)as(Pz & Bz).
exists nh,more,ks,r;split;[exact(Pz Pm)|split;[apply(sponge_block_table_frame mid _ hdr hdr Tab(N.le_refl _));[rewrite <-Globals;reflexivity|exact Dom|intros;rewrite <-Mem;reflexivity]|split;[right;exact Member|split;[right;rewrite K;destruct Path as[->| ->];discriminate|split;[apply leave_word;[discriminate|exact Rz]|split;[apply leave_word;[discriminate|exact Tz]|split;[exact Sz|]]]]]]].
eapply List.Forall_impl;[|exact Fr];intros f D;destruct f;cbn[saved_frame_data]in *;intuition.
apply Bz;assumption.
Qed.
End Qza6f.

Module Qza70.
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
Import Qz944.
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
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2cf Qz535.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9a6 Qz91d Qz2d0 Qz51 Qz55.
Import Qz9cb.
Theorem extension_prefix_saved_view {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start delete_prefix_binding s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(delete_prefix_binding,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->has_word s k w ->has_word t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
push_cursor u parent key level len /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\memory u=memory s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\evaluate(allocating_push true,u)=(None,z) /\t=leave_local s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(path_code _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(normal_bind_clock _ _ _ _ _ _ _ E)as Tick.
assert(Call:Qz81.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(insertion_matched_prefix s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(split_read_frame s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE)as(P & _).
assert(T:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u delete_match_guard=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,delete_match_guard;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then (n2w 1:word 64) else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold extension_choice in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(take_true _ _ _ _ Guard)in Arm.
assert(Nu:has_word u(strlit "node")node)by exact N.
rewrite(assign_from_word _ _ _ _ _ Nu Arm);left.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply leave_word;[congruence|];unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(take_false _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|split;[exact S|split;[exact L|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact BE|auto]]]]]]]]]].
Qed.
End Qza70.

Module Qza71.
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
Import Qz9b4 Qz9b1 Qz9b3 Qz9b5 Qz9b6 Qz9b0.
Import Qz9ac Qz92b Qz9a9 Qz9ab Qz9ad Qz9af Qz9b8.
Import Qz9b9 Qz97f Qza1.
Import Qz9ba Qz9bc Qz998 Qz90f Qz910 Qz90e Qz90d.
Import Qz9bd Qz911 Qz4bb.
Import Qz9be Qz7ab Qz1c6 Qz915.
Import Qz9bf Qz997 Qz996 Qz1c5.
Import Qz9c1 Qz9c0 Qz9c2 Qz2d0 Qz2cf Qz535 Qz55.
Import Qz9c3 Qz9ca Qz8f3.
Import Qz9cb Qz942 Qz9a6.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Import Qza70 Qza24.
Theorem extension_arm_saved_view {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start ext_delete_arm s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(memory t=memory s /\globals t=globals s /\has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k w,List.In k [strlit "go";strlit "top"] ->has_word s k w ->has_word t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u parent key level len /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\memory u=memory s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\evaluate(allocating_push true,u)=(None,z) /\after_extension_push z t).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(node_field_value s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:has_word a(strlit "node")node)by exact Nd.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(node_field_value a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start delete_prefix_binding en)in Site.
assert(S:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "node")node /\has_word en(strlit "key")key /\has_word en(strlit "level")level /\has_word en(strlit "klen")len).
{ unfold en,a,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(extension_prefix_saved_view start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & Mem & Gl & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Su & Lu & Mem & Gl & D & BE & Call & ->)].
- left;split;[exact Mem|split;[exact Gl|]];split;[repeat(apply leave_word;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w [<-|[<-|[]]] W;repeat(apply leave_word;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last].
assert(Post:after_extension_push last (leave_local s (leave_local a (leave_local en last(strlit "pl"))(strlit "sl"))(strlit "seg")))by(repeat(apply after_push_leave;[cbn;tauto|]);apply after_push_self).
exact(conj A(conj P(conj T(conj N'(conj Cursor(conj Su(conj Lu(conj Mem(conj Gl(conj D(conj BE(conj Call Post)))))))))))).
Qed.
End Qza71.

Module Qza72.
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
Import Qz9b3 Qz9b5 Qz5d5 Qza0c Qza14 Qza11 Qz964 Qz965 Qza0b Qz9da Qz630.
Import Qza15 Qz91f.
Import Qza16 Qza22.
Import Qza23 Qza24.

Import Qz367 Qz891 Qza30 Qz35d.

Import Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qza34 Qza35 Qza5d Qza6f Qza5c Qz7c.
Import Qza4e Qza36 Qz93c.
Theorem saved_extension_descent {F}(start s t:state 64 F)h hp live kinds hdr key len node level seg sl sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(allocating_push true)s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live node ->kinds node=extension_block ->split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->push_cursor s(saved_top fs)key level len ->
w2n level+w2n sl<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->evaluate(allocating_push true,s)=(None,t) ->lower<=clock t ->
exists q,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool Table Low In Kind Buf Key N S L (Top & K & Lv & Len) Bound Sp Stack Frames E Time.
destruct(reached_saved_trie_push start s t(push_extension_data node seg sl)h hp live kinds hdr sp fs lower M B Prior Saved At Pool Table Low Sp Top Stack Frames(conj N(conj S L))(conj In(conj Kind Buf))E Time)as(q & T & Go & G & Floor & Room & St & P & Tab & Data & Keep).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(delete_push_arena_observer start s (allocating_push true) lower M B Prior Saved eq_refl At ltac:(lia))as(base & fp & sp0 & (Heap & Fp & Sp0) & O).
rewrite Hp in Heap;injection Heap as <-;rewrite Sp in Sp0;injection Sp0 as <-.
destruct O as(_ & Hcap & Fcap & Space & _);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
pose proof(allocated_ext_selects_child s t node seg sl(saved_top fs)sp fp(path_code _ _(proj1 M)_ _ At)Sp Fp Space Top N S L ltac:(lia) E)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
pose proof(ext_push_level s t level sl Lv L E)as Level.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl)by(rewrite <-(n2w_w2n sl)at 1;apply frame_slot_offset;pose proof(w2n_lt len);lia).
assert(Stay:forall k w,framed k(allocating_push true)=true ->has_word s k w ->has_word t k w)by(intros k w Frame V;unfold has_word;rewrite(framed_sound k _ Frame _ _ _ E I);exact V).
exists q;split;[exact Edge|split;[exact Child|split;[exact Level|split;[lia|split;[exact Go|split;[exact T|split;[exact(Stay (strlit "key") key eq_refl K)|split;[exact(Stay (strlit "klen") len eq_refl Len)|]]]]]]]].
split;[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj St(conj P(conj Tab(conj Data(Keep _ _ Key)))))].
Qed.
End Qza72.

Module Qza73.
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
Import Qza23.

Import Qz367 Qz891 Qza30 Qz35d.

Import Qz366 Qz364 Qza31 Qz6e3 Qz365 Qzf0 Qz8f Qz1d0 Qz9c3.
Import Qza34 Qza35 Qza5d Qza6f Qza5c Qz7c.
Import Qza4e Qza24.
Lemma after_push_cursor {F}(s t:state 64 F)h hp live kinds hdr key len fs node level sp:
after_extension_push s t ->saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
saved_branch_cursor t h hp live kinds hdr key len fs node level sp.
Proof.
intros (State & Loc)(In & Nd & Lv & Le & Go & Top & K & Len & Sp & Stack & Pool & Tab & Frames & Buf).
assert(W:forall k w,~List.In k extension_temporaries ->has_word s k w ->has_word t k w)by(intros k w Ne H;unfold has_word;rewrite Loc by exact Ne;exact H).
split;[exact In|split;[apply W;[cbn;intuition discriminate|exact Nd]|split;[apply W;[cbn;intuition discriminate|exact Lv]|split;[exact Le|split;[apply W;[cbn;intuition discriminate|exact Go]|split;[apply W;[cbn;intuition discriminate|exact Top]|split;[apply W;[cbn;intuition discriminate|exact K]|split;[apply W;[cbn;intuition discriminate|exact Len]|]]]]]]]].
rewrite State at 1;split;[exact Sp|]. rewrite State;exact(conj Stack(conj Pool(conj Tab(conj Frames Buf)))).
Qed.
End Qza73.

Module Qza74.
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
Import Qza4e Qza71 Qza72 Qza73 Qza2e Qza4b Qza36.
Theorem saved_extension_arm {F}(start s t:state 64 F)h hp live kinds hdr key len node level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start ext_delete_arm s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->has_word s(strlit "node")node ->has_word s(strlit "go")(n2w 0) ->
push_cursor s(saved_top fs)key level len ->w2n level<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->evaluate(ext_delete_arm,s)=(None,t) ->lower<=clock t ->
(has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs) \/
exists q seg sl,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool T Low In Kind Key Nd Off (Top & K & Lv & Len) Bound Sp Stack Frames E Time.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
destruct(extension_arm_saved_view start s t h hp live kinds hdr node seg sl key level len(saved_top fs)(proj1 M)At Pool T Nd Seg Sl K Lv Len Top E)as[(Mem & Gl & R & P & Tab & Loc)|(Fit & u & z & Hit & P & Tab & N & Cursor & S & L & Mem & Gl & D & BE & Run & Post)].
- pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(_ & Buf).
left;split;[apply Loc;[cbn;tauto|exact Off]|exists hp,live,kinds,node].
split;[exact P|split;[exact Tab|split;[right;exact In|split;[right;rewrite Kind;discriminate|split;[exact R|split;[apply Loc;[cbn;tauto|exact Top]|split]]]]]].
+ apply(saved_stack_frame s t _ _ Stack);intros;rewrite Mem;reflexivity.
+ eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[saved_frame_data]in *;intuition.
- destruct(split_read_frame s u h hp live kinds Mem Gl D BE)as(_ & Buf).
assert(StackU:saved_stack_at u(w2n sp)fs)by(apply(saved_stack_frame s u _ _ Stack);intros;rewrite Mem;reflexivity).
assert(FramesU:List.Forall(saved_frame_data u h hp live kinds)fs)by(eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[saved_frame_data]in *;intuition).
assert(Old:split_buffer s h hp live kinds seg sl)by(apply(pool_stored_buffer s h hp live kinds node seg sl Pool In);[right;exact Kind|exact Seg|exact Sl]).
rewrite word_sub_w2n in Fit by(apply WORD_LS;lia).
pose proof(proj1 Post)as St;assert(TimeZ:lower<=clock z)by(rewrite St in Time;exact Time).
destruct(saved_extension_descent start u z h hp live kinds hdr key len node level seg sl sp fs lower M B Prior Saved Hit P Tab Low In Kind(Buf _ _ Old)(Buf _ _ Key)N S L Cursor ltac:(lia) ltac:(rewrite Gl;exact Sp) StackU FramesU Run TimeZ)as(q & Cur).
right;exists q,seg,sl;apply(after_push_cursor z t _ _ _ _ _ _ _ _ _ _ _ Post);rewrite Mem in Cur;exact Cur.
Qed.
End Qza74.

Module Qza75.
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

Import Qz942 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913.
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
Import Qz976.
Import Qz997 Qz941 Qz2d2 Qz5ec.
Import Qz9f9 Qzb3 Qz42.
Import Qz9b9 Qz9e1 Qz9fa Qz9b5.
Import Qz8f3 Qz7 Qz4a Qz973.
Import Qz9c3 Qza03 Qza0d Qza0e.
Import Qza38.
Import Qz5d5 Qza4a Qza46.
Import Qza34 Qza35 Qza37 Qza4b Qz440 Qz9ab.
Import Qza74 Qza73 Qza4e Qza5d Qza24.
Theorem saved_extension_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start erase_step s ->live node ->kinds node=extension_block ->node<>n2w 0 ->
w2n hdr<=w2n h ->w2n hp<=w2n sp ->saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
(has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs) \/
exists q seg sl child,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)child(level+sl)%w q.
Proof.
intros M B Prior Saved At In Kind Nz Low HeapBelow (_ & N & Lev & Bound & Go & Top & Key & Len & Sp & Stack & Pool & Table & Frames & KeyBuf) E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 2)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 2)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1e.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_true _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 6) invalidate_site eq_refl (dispatch_locals s(theWord(memory s node))) u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
assert(Su:saved_stack_at u(w2n sp)fs).
{ apply(saved_stack_frame s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(saved_frame_data u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[saved_frame_data]in *;intuition. }
destruct(saved_extension_arm start u z h hp live kinds hdr key len node level sp fs lower M B Prior Saved Hit Pu Tu Low In Kind(Buf _ _ KeyBuf)
(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N) Off
(conj(Keep top_key _ ltac:(discriminate) ltac:(discriminate)Top)(conj(Keep(strlit "key")key ltac:(discriminate) ltac:(discriminate) Key)(conj Lv Ln))) Bound SpU Su Fu Run Time)as[(Stop & hp1 & more & ks & r & P & T & V & Good & R & TopZ & Sz & Data)|(q & seg & sl & Cur)].
- left;split;[apply leave_word;[discriminate|exact Stop]|exists hp1,more,ks,r].
split;[exact P|split;[exact T|split;[exact V|split;[exact Good|split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact TopZ]|exact(conj Sz Data)]]]]]].
- right;exists q,seg,sl,(theWord(memory u(node+n2w 48)%w));eapply after_push_cursor;[apply after_push_leave;[cbn;tauto|apply after_push_self]|exact Cur].
Qed.
End Qza75.

Module Qza76.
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
Import Qza4e Qza63 Qza5d Qza34 Qza35 Qza25 Qz7c.
Import Qza75.
Theorem descend_saved_stack {F}(start:state 64 F)h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->w2n hdr<=w2n h ->
forall initial mid initial_fs n l ptr,reached Qz1e.entry_call start erase_loop initial ->evaluate(erase_loop,initial)=(None,mid) ->lower<=clock mid ->
saved_branch_cursor initial h hp live kinds hdr key len initial_fs n l ptr ->
exists low fs,scratchStart<=low /\saved_unwind_inputs mid h hdr low fs.
Proof.
intros M B Prior Saved Low initial;remember(clock initial)as fuel eqn:Clock;revert initial Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros initial -> mid initial_fs n l ptr Begin E Time C0.
destruct(follow_branch_chain start h hp live kinds hdr key len lower M B Prior Saved Low initial mid initial_fs n l ptr Begin E Time C0)as(s & extra & node & lev & sp & At & Loop & Cur & End & _ & Down & _).
set(fs:=extra++initial_fs)in *.
pose proof(evaluate_clock _ _ _ _ Loop)as Cs.
pose proof Cur as(_ & _ & _ & _ & Go & _ & _ & _ & Sp & _ & Pool & _).
destruct(delete_concat_arenas start s erase_loop lower M B Prior Saved(proj1 delete_concat_sites) At ltac:(lia))as(base & fp & scratch & (Heap & _ & S) & _ & Cap & Fp & SpLo & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
unfold erase_loop in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord bool_decide]in Loop;destruct(clock s=?0)eqn:Tick;[discriminate Loop|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Loop.
assert(Site:reached Qz1e.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate Loop.
- pose proof(evaluate_clock _ _ _ _ Loop)as Cu.
assert(Done:has_word u(strlit "go")(n2w 0) ->saved_unwind_inputs u h hdr(w2n sp)fs ->exists low frames,scratchStart<=low /\saved_unwind_inputs mid h hdr low frames).
{ intros Off Ready;assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Stop in Loop;injection Loop as ->;exists(w2n sp),fs;split;[lia|exact Ready]. }
destruct(classic(node<>n2w 0 /\kinds node=extension_block))as[(Nz & Kind)|Other].
+ pose proof(proj1 Cur)as Live;destruct Live as[Z|In];[contradiction|].
destruct(saved_extension_row start(dec_clock s)u h hp live kinds hdr node key len lev sp fs lower M B Prior Saved Site In Kind Nz Low ltac:(lia) Cur Row ltac:(lia))as[(Off & Ready)|(q & seg & sl & child & Next)].
* exact(Done Off Ready).
* pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH (clock u) ltac:(lia) u eq_refl mid (saved_extension q node seg sl::fs)child(lev+sl)%w q);[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|exact Loop|exact Time|exact Next].
+ destruct(nonextension_chain_row start(dec_clock s)u h hp live kinds hdr key len fs node lev sp lower M B Prior Saved Low ltac:(lia) Cap ltac:(lia)Site Cur End ltac:(tauto) Row ltac:(lia))as(Off & Ready);exact(Done Off Ready).
Qed.
End Qza76.

Module Qza77.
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
Theorem unwind_saved_stack {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall fs s t,saved_unwind_inputs s h hdr low fs ->reached Qz1e.entry_call start(While stack_guard erase_unwind)s ->
evaluate(While stack_guard erase_unwind,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved Low Floor fs;induction fs as[|f fs IH];intros s t Cur At E Time.
- destruct Cur as(hp & live & kinds & r & P & T & V & _ & R & Top & _).
change(has_word s top_key(n2w 0))in Top.
assert(G:eval s stack_guard=Some(ValWord(n2w 0)))by(cbn[stack_guard run_guard eval];rewrite Top;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;injection E as <-.
exists r;split;[exact R|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj P V)|exact T]].
- destruct f as[q node seg len|q node idx].
+ pose proof Cur as(hp & live & kinds & r & P & T & V & _ & R & Top & ((Lo & Nz & _) & _ ) & _).
change(has_word s top_key q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s stack_guard=Some(ValWord(n2w 1)))by(cbn[stack_guard run_guard eval];rewrite Top;cbn[ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]).
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(delete_unwind_arenas start s lower M B Prior Saved At ltac:(lia))as(base & fp & sp & (Heap & _) & _ & Cap & _).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_unwind,dec_clock s))as[[o|]mid]eqn:Row.
* pose proof(byte_flow_sound erase_unwind eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
* assert(Site:reached Qz1e.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz1e.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
apply(IH mid t);[apply(saved_extension_unwind_step start(dec_clock s)mid h hdr low q node seg len fs lower M B Prior Saved Low Floor Site);[intros hp2 H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp2))in H;rewrite Heap in H;injection H as <-;exact Cap|exact Cur|exact Row|lia]|exact Next|exact E|exact Time].
+ destruct(unwind_branch_chain start h hdr low lower M B Prior Saved Low Floor [saved_branch q node idx]fs s t ltac:(constructor;[exact I|constructor]) Cur At E Time)as(mid & Ready & Next & Tail & _).
exact(IH mid t Ready Next Tail Time).
Qed.
End Qza77.

Module Qza78.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qza10.
Import Qz6e3 Qza11.
Import Qz973 Qz93f Qze3.
Import Qz5d5 Qza16.
Import Qza76 Qza77 Qza34 Qza4e Qza35 Qza25.
Theorem saved_delete_body {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live_child live node ->
has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")(n2w 0) ->has_word s(strlit "klen")len ->split_buffer s h hp live kinds key len ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Nd K Lv Len Buffer E Time.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- pose proof(evaluate_clock _ _ _ _ E)as TailBound;cbn [leave_local set_locals clock]in Time.
pose proof(evaluate_clock _ _ _ _ D)as DescentTime.
destruct(delete_concat_arenas start(delete_start s) erase_loop lower M B Prior Saved(proj1 delete_concat_sites) Visit ltac:(lia))as(base & fp & sp & (_ & _ & Sp) & _).
assert(Stack:saved_stack_at(delete_start s)(w2n sp)[])by(split;[exact I|split;[constructor|exact I]]).
assert(Cur:saved_branch_cursor(delete_start s) h hp live kinds hdr key len [] node(n2w 0)sp).
{ split;[exact In|];unfold delete_start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|apply N.le_0_l|split;[assumption|]|split;[reflexivity|]|split;[apply N.le_0_l|]|split;[constructor|]]. }
destruct(descend_saved_stack start h hp live kinds hdr key len lower M B Prior Saved Low(delete_start s)u [] node(n2w 0)sp Visit D ltac:(lia) Cur)as(low & frames & Floor & Ready).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ D))as TailSite.
pose proof(reached_child _ _ _ _ _ _ TailSite(seq_left_run _ _ _))as UnwindSite.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While stack_guard erase_unwind,u))as[[o|]finish]eqn:U.
* injection E as -> _;exact(False_rect _ (byte_flow_sound(While stack_guard erase_unwind)eq_refl _ _ _ U)).
* pose proof(evaluate_clock _ _ _ _ E)as ReturnBound.
destruct(unwind_saved_stack start h hdr low lower M B Prior Saved Low Floor frames u finish Ready UnwindSite U ltac:(lia))as(r & R & Own & T).
destruct(encoding_return finish _ (Var Local(strlit "res"))r ret R E)as(-> & ->).
exists r;auto.
Qed.
End Qza78.

Module Qza79.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qz7ab Qz6e3 Qza12 Qza11.
Import Qza13 Qz5d5 Qz973.
Import Qza78.
Theorem saved_delete_wrapper {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start delete_wrapper s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live_child live node ->
has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")(n2w 0) ->has_word s(strlit "klen")len ->split_buffer s h hp live kinds key len ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Node K Lv Len Buffer E Time;pose proof(proj1 M)as Cstart;pose proof(path_code _ _ Cstart _ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached Qz1e.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(handled_call_clock _ _ _ caller _ Try)]]]. }
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:has_word caller(strlit "key")key /\has_word caller(strlit "klen")len /\has_word caller(strlit "level")(n2w 0)).
{ unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).

lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseClock;pose proof(evaluate_clock _ _ _ _ Return)as ReturnClock.
change(clock u<=clock finish)in ReleaseClock;cbn[leave_local set_locals clock]in Time.
destruct(saved_delete_body start entry finish h hp live kinds node hdr key len rv lower M B Prior Saved Visit Low Table Pool In N Ky Lvl Ln Buffer Inner ltac:(lia))as(r & -> & Own & Ready).
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|split].
- change(path_returned_root u h r);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
change(path_returned_root done_ h r)in Own.
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Own.
- change(sponge_block_table u hdr).
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End Qza79.

Module Qza7a.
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
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz921 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Qz937 Qz938 Qz93b Qz93e Qz93f Qz63 Qz65 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz55 Qzf Qz7c Qz19 Qz1c5.
Import Qz94b Qz936 Qz64 Qz365 Qz94a Qz94d Qz94c Qz8ad.
Import Qz94e Qz4d Qz389.


Import Qz2b5.
Import Qz891.
Import Qz75b Qz2cd Qz2ce Qz2b1 Qz88 Qz56.
Import Qz97b.
Import Qz9dd Qz9da.
Import Qz976.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f Qz173.
Import Qz9db Qz9dc Qz67 Qz1c6.
Import Qz9fb Qz9b5 Qz9b9 Qz9b3 Qz9de Qz9c3 Qz9b1 Qz9b4 Qz535 Qz911 Qz913 Qz9ac.
Import Qza07 Qz8f3.
Import Qz973 Qza13 Qza11 Qz9fc.
Import Qze3 Qz5d5.
Import Qza79.
Theorem saved_delete_setter {F}(start s t:state 64 F) h node hdr lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->path_replacement t h /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At H Old Forest Cell Low Table E Time;
destruct(encoded_index_buffer s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & Buffer).
rewrite Cell in R;injection R as <-.
assert(Pool:split_path_pool s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached setter_delete s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
cbn [OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
destruct(saved_delete_wrapper start entry z h hp live kinds node hdr key len v lower M B Prior Saved Site Low Table Pool Valid N Ky Lv Ln Buffer Run Time)as(r & -> & Ready & T).
split;[|exact T];eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qza7a.

Module Qza7b.
Import Qz9c4.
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
Import Qz99b Qza45.
Theorem framed_stored_branch_insert_terminal (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node ptr len:
split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(insert_terminal,s)=(None,t) ->has_word t(strlit "r")node /\split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
Proof.
intros Pool Tab Low In Kind N P L E;destruct(seq_done _ _ _ _ E)as(u & A & Tail);destruct(seq_done _ _ _ _ Tail)as(z & B & Save).
destruct((framed_branch_value_store track) s u h hp live kinds hdr node 160 (Var Local(strlit "vptr"))ptr Pool In Kind(or_introl eq_refl)Tab Low N P A)as(Pu & Tu & Lu & Bu & _ & Mu).
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u(strlit "vlen")len)by(unfold has_word;rewrite Lu;exact L).
destruct((framed_branch_value_store track) u z h hp live kinds hdr node 168 (Var Local(strlit "vlen"))len Pu In Kind(or_intror eq_refl)Tu Low Nu Vu B)as(Pz & Tz & Lz & Bz & _ & Mz).
assert(Nz:has_word z(strlit "node")node)by(unfold has_word;rewrite Lz;exact Nu).
rewrite(assign_from_word _ _ _ _ _ Nz Save);split;[reflexivity|split;[exact Pz|split;[exact Tz|split]]].
- intros k l H;exact(Bz k l(Bu k l H)).
- intros a X Y;change(memory z a=memory s a);rewrite Mz,Mu by assumption;reflexivity.
Qed.
End Qza7b.

Module Qza7c.
Import Qz9c4.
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
Import Qza7b Qz99c Qz99a Qz99b Qz425 Qz2d1 Qz2d2 Qza03 Qz55 Qz56.
Theorem framed_stored_insert_branch (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node key len level ptr size:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->
split_buffer s h hp live kinds key len ->has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
has_word s(strlit "go")(n2w 0) ->evaluate(insert_branch,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\has_word t(strlit "r")node /\
((has_word t(strlit "go")(n2w 0) /\forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a) \/
exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory s slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s).
Proof.
intros C Pool Tab Low In Kind Buf N Keys Le Go E.
destruct Keys as(K & Len & Lv & P & V).
let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t))in E.
pose proof(compare_locals s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(take_true _ _ _ _ G)in E.
destruct((framed_stored_branch_insert_terminal track) s t h hp live kinds hdr node ptr size Pool Tab Low In Kind N P V E)as(R & Pt & T & Keep & Writes).
split;[exact Pt|split;[exact T|split;[exact Keep|split;[exact R|left;split;[unfold has_word;rewrite(framed_sound(strlit "go")insert_terminal eq_refl _ _ _ E I);exact Go|exact Writes]]]]].
- rewrite(take_false _ _ _ _ G)in E;change(evaluate(branch_index_arm,s)=(None,t))in E.
assert(Lt:w2n level<w2n len)by(destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[assert(level=len)by(rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity);subst;assert(T:bool_decide(len=len)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct Buf as(([Empty|Slice] & _) & _);[subst len;change(w2n level<0)in Lt;lia|].
destruct(indexed_branch_selection s t kinds live node key len level(w2n hp) Graph In Kind N K Lv Slice Lt E)as(i & Small & R & Slot & Child & Valid & Mem).
pose proof(read_only_sound no_reads (@no_reads_sound F) branch_index_arm eq_refl s t None C E)as Obs.
pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);pose proof(f_equal snd Obs:globals t=globals s)as Gl.
destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(Pt & Keep).
split;[exact(Pt Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Keep|split;[exact R|right;exists i;exact(conj Small(conj(branch_setup_running s t E)(conj Slot(conj Child(conj Valid Mem)))))]]]].
Qed.
End Qza7c.

Module Qza7d.
Import Qz9c4.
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
Theorem framed_stored_branch_dispatch (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\has_word t(strlit "r")node /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table E;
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
destruct((framed_stored_insert_branch track) u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf) Nu Args Bound Off Choice)as(Pz & Tz & Bz & R & Arm).
split;[exact Pz|split;[exact Tz|split;[intros k l H;exact(Bz k l(KeepBuf k l H))|split;[apply leave_word;[discriminate|exact R]|]]]].
destruct Arm as[(Done & _)|(i & Small & On & S & Ch & Valid & Mem)].
- left;apply leave_word;[discriminate|exact Done].
- right;exists i;split;[exact Small|];cbv zeta;change(memory(leave_local s z(strlit "k")))with(memory z);rewrite Mem.
split;[apply leave_word;[discriminate|exact On]|split;[apply leave_word;[discriminate|exact S]|split;[apply leave_word;[discriminate|exact Ch]|exact Valid]]].
Qed.
End Qza7d.

Module Qza7e.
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
Import Qz944.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz891 Qzc3.
Import Qz75b Qz2cd Qz2ce Qz65 Qz2b1 Qz7c Qz19 Qz88 Qz64 Qz55 Qz56.
Import Qz976.
Import Qz9b7 Qz973 Qz50 Qz51.
Import Qz75d.
Theorem root_insert_tail_frame {F}(s t:state 64 F)root:
code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")root ->evaluate(insert_tail,s)=(None,t) ->
has_word t(strlit "result")root /\memory t=memory s /\globals t=globals s /\
forall slot child,has_word s(strlit "next_slot")slot ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")slot /\has_word t(strlit "node")child.
Proof.
intros C Zero R E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E)as(u & Put & Rotate).
unfold write_parent_link in Put;pose proof(branch_guard s _ (n2w 0)(n2w 0)Zero)as G;rewrite(take_true _ _ _ _ G)in Put.
rewrite(assign_from_word _ _ _ _ _ R Put)in Rotate.
lazymatch type of Rotate with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate)as Obs.
split;[unfold has_word;rewrite(framed_sound(strlit "result")rotate_cursor eq_refl _ _ _ Rotate I);reflexivity|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]]].
intros slot child S N;apply(rotate_child en t slot child);[exact S|exact N|exact Rotate].
Qed.
End Qza7e.

Module Qza7f.
Import Qz9c4.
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
Theorem framed_stored_root_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_row,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "result")node /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")slot /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table E.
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
pose proof(evaluate_invariants _ _ _ _ Tail)as(D & _ & BE & _);destruct(split_read_frame z fin h hp live kinds Mem Gl D BE)as(Pf & Bf).
split;[exact(Pf Pz)|split;[apply((transport_index_table_frame track) z fin hdr hdr Tz(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply leave_word;[discriminate|]);exact Res|]]]].
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i & Small & On & S & Ch & Valid)].
- left;repeat(apply leave_word;[discriminate|]);exact(Go _ Done).
- destruct(Select _ _ S Ch)as(Sf & Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition stored_root_branch_row {F} := @framed_stored_root_branch_row true F.
End Qza7f.
