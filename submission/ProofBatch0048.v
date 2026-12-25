From Candidate Require Import ProofBatch0046 ProofBatch0044 ProofBatch0007 ProofBatch0000 ProofBatch0004 ProofBatch0029 ProofBatch0036 ProofBatch0025 ProofBatch0045 ProofBatch0002 ProofBatch0028 ProofBatch0010 ProofBatch0026 ProofBatch0038 ProofBatch0005 ProofBatch0022 ProofBatch0003 ProofBatch0024 ProofBatch0034 ProofBatch0032 ProofBatch0027 ProofBatch0033 ProofBatch0006 ProofBatch0042 ProofBatch0014 ProofBatch0037 ProofBatch0047 ProofBatch0039 ProofBatch0040 ProofBatch0041 ProofBatch0021 ProofBatch0020 ProofBatch0008 ProofBatch0016 ProofBatch0023 ProofBatch0012 ProofBatch0011 ProofBatch0043 ProofBatch0013 ProofBatch0001 ProofBatch0030 ProofBatch0031 ProofBatch0035 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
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
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qza80.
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
Import Qz9ba Qz998 Qz90f Qz910 Qz90e Qz90d.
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
Import Qz425 Qza68 Qz9bc Qz75b.
Definition indexed_child_slot (live:word 64->Prop)(kinds:word 64->trie_block_kind)(slot:word 64):=
exists parent,live parent /\((kinds parent=extension_block /\slot=(parent+n2w 48)%w) \/
(kinds parent=branch_block /\exists i,i<16 /\slot=slot_address parent i)).
Theorem framed_stored_parent_link (track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:
split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->indexed_child_slot live kinds slot ->
live_child live r ->has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->evaluate(write_parent_link,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
locals t=locals s /\globals t=globals s /\memory t slot=panSem.Word r /\(forall a,a<>slot ->memory t a=memory s a).
Proof.
intros P T Low (node & In & Slot) V S R E.
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks node In)as Fit;pose proof(Above node In)as Lo.
assert(Range:w2n node<w2n slot /\w2n slot<w2n hp).
{ destruct Slot as[(K & ->)|(K & i & Small & ->)];rewrite K in Fit;cbn[trie_block_bytes]in Fit;unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold write_parent_link in E;pose proof(branch_guard s _ slot(n2w 0) S)as G;destruct(bool_decide(slot=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst slot;change(w2n node<0 /\0<w2n hp)in Range;lia|].
rewrite(take_false _ _ _ _ G)in E.
destruct(stored_word s t (Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_ & Cell & Away);destruct(store_keeps_bindings _ _ _ _ E)as(L & Gl).
assert(Kept:split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l).
{ destruct Slot as[(Kind & ->)|(Kind & i & Small & ->)].
- destruct((framed_pool_extension_attachment track) s t h hp live kinds hdr node r (Var Local(strlit "slot"))(Var Local(strlit "r")) P In Kind V T Low S R E)as(Pt & _ & Buf & _);auto.
- exact(pool_branch_attachment s t h hp live kinds node i r (Var Local(strlit "slot"))(Var Local(strlit "r")) P In Kind Small V S R E). }
destruct Kept as(Pt & Buf);split;[exact Pt|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ H;apply Away;intros ->;lia]|exact(conj Buf(conj L(conj Gl(conj Cell Away))))]].
Qed.
End Qza80.

Module Qza81.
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
Import Qz921 Qz9da.
Definition insert_arm_path:=[binding_tail;declaration_tail;seq_first;conditional_no].
Example insert_arm_origin:unique_route insert_arm_path (calls_named(strlit "_mpt_insert_node")) setter_body insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem insertion_arm_encoded_key {F}(start s:state 64 F):
code start=guest_table ->(forall st,reached Qz1e.entry_call start setter_body st ->conversion_start st) ->
reached Qz1e.entry_call start insert_set_call s ->setter_encoded_key s.
Proof.
intros C Input At.
destruct(recover_route _ _ _ _ _ _ insert_arm_origin C At) as(st & Site & Path).
destruct(Input st Site) as(hp & n & Hp & Lim & K & Fit).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & Decl & p3 & st3 & [= <-] & SeqEdge & p4 & st4 & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ insert_arm_origin Cs Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m")) as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val Cs Hp Lim En Fit Exec) as(mode & _ & Eq & _).
destruct Eq as(-> & _ & Cap & Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all: try match goal with H: (if ?b then _ else _)=_ |- _=>destruct b in H;[discriminate H|] end.
all: eexists;eexists;eexists;split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qza81.

Module Qza82.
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
Import Qz97b.
Import Qz9da Qz976.
Import Qz997.
Import Qza81 Qz922 Qz924 Qz923.
Definition insert_body_marker(p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Example insert_body_single_call:called_once insert_body_marker(strlit "_mpt_insert_node")insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition insert_args:=match insert_set_call with panLang.Call _ _ es=>es|_=>[] end.
Theorem reached_insert_entry_operands {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
delete_entry_key s /\exists ptr len,has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")len.
Proof.
intros M B At;pose proof(proj1 M) as C.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_insert_node) start s insert_body_single_call eq_refl C At) as(st & args & ls & rt & Site & (_ & A) & (vs & Args & Look & Tick) & ->).
change(insert_args=args) in A;subst args.
destruct(insertion_arm_encoded_key start st C (fun u=>reached_setter_conversion start u M B) Site) as(key & len & floor & Pair & Slice & Cap).
change(OPT_MMAP(eval st)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args;cbn [OPT_MMAP eval] in Args.
rewrite Pair in Args;destruct(FLOOKUP(locals st)(strlit "root")) as[root|],(FLOOKUP(locals st)(strlit "vptr")) as[v|],(FLOOKUP(locals st)(strlit "vlen")) as[n|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn [List.map] in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H|H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _ |- _=>cbn [snd] in H end.
assert(V:exists w,v=ValWord w) by(apply shaped_one;congruence).
assert(N:exists w,n=ValWord w) by(apply shaped_one;congruence).
destruct V as(p & ->);destruct N as(l & ->);split.
- exists key,len,floor;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
- exists p,l;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
Qed.
End Qza82.

Module Qza83.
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
Import Qz977.
Import Qz978.
Import Qz88 Qz42 Qz2d9 Qza82 Qz2b1 Qz762 Qz761 Qz75d Qz93d Qz99d.
Definition insert_loop_mark(p:prog 64):=match p with While _ (Dec r _ _ (Dec n _ _ (Dec k _ _ _)))=>
bool_decide(r=strlit "r") &&bool_decide(n=strlit "next_node") &&bool_decide(k=strlit "next_slot")|_=>false end.
Definition insert_spine_mark(p:prog 64):=match p with Seq a _=>insert_loop_mark a|_=>false end.
Example insert_loop_sites:origins_checked insert_loop_mark(immediate_mark insert_loop_mark)no_origin /\
guest_sites(immediate_mark insert_loop_mark)Qz1e.entry_call=[insertion_tail;While descent_guard insert_row] /\
unique_route[declaration_tail;declaration_tail;declaration_tail]insert_spine_mark(function_body guestFn__mpt_insert_node)insertion_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition live_insert_inputs {F}(s:state 64 F):=exists key len floor ptr size,
cursor_or_empty s /\has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "vptr")ptr /\
has_word s(strlit "vlen")size /\nibble_slice s key len floor /\floor<=w2n heap_limit.
Lemma row_passes_insert_inputs {F}(s t:state 64 F):code s=guest_table ->live_insert_inputs s ->
evaluate(insert_row,s)=(None,t) ->inactive(strlit "go")t \/live_insert_inputs t.
Proof.
intros C(key & len & floor & ptr & size & Cur & K & L & P & V & Slice & Cap) E.
destruct(insert_row_cache s t C Cur E) as[Off|(Next & n & slot & N & S & Change)];[left;exact Off|].
right;exists key,len,floor,ptr,size;split;[exact Next|].
assert(Keep:forall k w,framed k insert_row=true ->has_word s k w ->has_word t k w).
{ intros k w Fm Old;unfold has_word;rewrite(framed_sound k insert_row Fm s t None E I);exact Old. }
split;[exact(Keep (strlit "key") _ eq_refl K)|split;[exact(Keep (strlit "klen") _ eq_refl L)|split;[exact(Keep (strlit "vptr") _ eq_refl P)|split;[exact(Keep (strlit "vlen") _ eq_refl V)|split;[|exact Cap]]]]].
apply(cleared_key_slice s t _ _ key len floor E);[intro a;rewrite Change;destruct(bool_decide _);auto|exact Slice].
Qed.
End Qza83.

Module Qza84.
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
Import Qz97b.
Import Qz9da Qz976.
Import Qz997.
Import Qza81 Qz922 Qz924 Qz923.
Import Qza82.
Lemma reached_insert_node_word {F}(start s:state 64 F):mapped start ->
reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->exists node,has_word s(strlit "node")node.
Proof.
intros M At;pose proof(proj1 M) as C;destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_insert_node) start s insert_body_single_call eq_refl C At)
as(st & args & ls & rt & Site & _ & (vs & Args & Look & _) & ->).
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn [List.map] in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H|H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with H:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(shaped_one v(eq_sym H)) as(w & ->);clear H end.
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity.
Qed.
End Qza84.

Module Qza85.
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
Import Qz977.
Import Qz978.
Import Qz88 Qz42 Qz2d9 Qz2b1 Qz762 Qz761 Qz75d Qz93d Qz99d.
Import Qza83 Qza84 Qza82 Qz924 Qz5f3 Qz2b5.
Lemma initial_insert_inputs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start insertion_tail s ->live_insert_inputs s.
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
exists key,len,floor,ptr,size;split.
- left;exists(n2w 0),node;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nd|contradiction]].
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj K(conj L(conj P(conj V(conj Slice Cap))))).
Qed.
Theorem reached_insert_loop_inputs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/live_insert_inputs s.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;right;exact(initial_insert_inputs start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as[Off|Input].
+ exfalso;assert(Z:eval before descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as <-;contradiction end.
+ exact(row_passes_insert_inputs (dec_clock before) s (path_code _ _ (proj1 M) _ _ At) Input Run).
Qed.
End Qza85.

Module Qza86.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qz93 Qzf.
Import Qz150 Qz2d3 Qz2d2.
Import Qz2d4.
Import Qz18 Qz2d5 Qze1 Qz7c Qz207 Qzc Qz10.
Definition pending_remaining_weak {F} (s:state 64 F):=
inactive(strlit "go")s \/ remaining_at s "next_level"<=remaining_at s "level".
Lemma preserve_pending_remaining_weak {F} (s t:state 64 F):same_slots cursor_keys s t ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros Keep [Off|Less];[left;unfold inactive,has_word in *;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma modular_advance_weak (length level step:word 64):w2n step<=w2n(length-level)%w ->
w2n(length-(level+step) )%w<=w2n(length-level)%w.
Proof. intros Bound;rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma remaining_advance_weak {F} d (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->
eval s d=Some(ValWord step) ->w2n step<=w2n(length-level)%w ->
evaluate(advance_by d,s)=(None,t) ->pending_remaining_weak t.
Proof.
intros L K D B E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite V in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;destruct(is_valid_value _ _ _ _) in Tail;[injection Tail as <-|discriminate].
right;unfold remaining_at,local_index,ordered_index;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step) )%w<=w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply modular_advance_weak;exact B.
Qed.
Lemma preserved_remaining_weak {F} p (s t:state 64 F):
forallb(fun k=>framed k p) cursor_keys=true ->evaluate(p,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros C E;apply preserve_pending_remaining_weak;intros k H;apply forallb_forall with(x:=k) in C;[exact(framed_sound k p C s t None E I)|exact H].
Qed.
Lemma unbind_remaining_weak {F} k (s t:state 64 F):unbound_key cursor_keys k=true ->pending_remaining_weak t ->pending_remaining_weak(leave_local s t k).
Proof.
intros Good;apply preserve_pending_remaining_weak;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

Lemma child_remaining_weak {F} a b c d (s t:state 64 F) level length step:
framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->w2n step<=w2n(length-level)%w ->
evaluate(Seq a(Seq b(Seq c(advance_by d))),s)=(None,t) ->pending_remaining_weak t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B1 & Rest);destruct(sequence_normal _ _ _ _ Rest) as (z & C & Run).
assert(Keep:forall k,framed k (Seq a(Seq b c))=true -> FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn [framed] in H;apply Bool.andb_true_iff in H as [Fa H];apply Bool.andb_true_iff in H as [Fb Fc].
rewrite(framed_sound k c Fc v z None C I),(framed_sound k b Fb u v None B1 I);exact(framed_sound k a Fa s u None A I). }
apply(remaining_advance_weak d z t level length step);[unfold has_word;rewrite(Keep _ Fr);exact Lv|unfold has_word;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma extension_match_remaining_weak {F} (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->has_word s(strlit "pl")step ->
w2n step<=w2n(length-level)%w ->evaluate(extension_matched,s)=(None,t) ->pending_remaining_weak t.
Proof.
intros L K P B E;eapply child_remaining_weak in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn [eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Theorem branch_remaining_weak {F} (s t:state 64 F):evaluate(insert_branch,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros E Old;let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t)) in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
destruct(FLOOKUP(locals s)(strlit "level")) as [[[level]| | ]|] eqn:L;try discriminate Test;
destruct(FLOOKUP(locals s)(strlit "klen")) as [[[len]| | ]|] eqn:K;try discriminate Test.
pose proof(compare_locals s _ _ level len L K) as Guard;destruct(bool_decide(level=len)) eqn:Eq.
- rewrite(take_true _ _ _ _ Guard) in E;eapply preserved_remaining_weak;[|exact E|exact Old];reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (idx & done0 & Read & Body & ->).
apply unbind_remaining_weak;[reflexivity|].
eapply child_remaining_weak in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact K]|].
change(1<=w2n(len-level)%w);apply words_differ_remaining;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same.
Qed.
Theorem extension_remaining_weak {F} (s t:state 64 F):
code s=guest_table ->evaluate(insert_extension,s)=(None,t) ->
pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros Code E Pending.
destruct(normal_decl _ _ _ _ _ _ E) as (x & u & Read & B & ->).
destruct(successful_node_read s 32 x Read) as (node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_decl _ _ _ _ _ _ B) as (y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as [sl] eqn:Len;rewrite(node_field_value a node 40 sl y Na Len Read2) in Call.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as (vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:has_word b(strlit "seg")seg) by(unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word b(strlit "sl")sl) by apply bind_same.
destruct(cursor_arguments b vs seg sl S L Args) as (key & level & klen & K & Lv & Kl).
assert(Site:Qz81.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run) as (w & -> & _ & Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z)) in *.
assert(Has:has_word after(strlit "pl")w /\ has_word after(strlit "sl")sl /\ has_word after(strlit "level")level).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as (Pl & Sl & Current).
assert(Length:has_word after(strlit "klen")klen) by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply unbind_remaining_weak;[reflexivity|apply unbind_remaining_weak;[reflexivity|apply unbind_remaining_weak;[reflexivity|]]].
pose proof(compare_locals after _ _ w sl Pl Sl) as Guard;destruct(bool_decide(w=sl)) eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(take_true _ _ _ _ Guard) in Tail.
exact(extension_match_remaining_weak after done0 level klen sl Current Length Pl Bound Tail).
- rewrite(take_false _ _ _ _ Guard) in Tail;eapply preserved_remaining_weak;[|exact Tail|];[reflexivity|].
apply(preserve_pending_remaining_weak s);[|exact Pending]. intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition remaining_post_weak p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Lemma local_post_weak p : forallb(fun k=>framed k p)cursor_keys=true -> remaining_post_weak p.
Proof. intros C s t _;exact(preserved_remaining_weak p s t C). Qed.
Lemma seq_post_weak a b:remaining_post_weak a ->remaining_post_weak b ->remaining_post_weak(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma if_post_weak g a b:remaining_post_weak a ->remaining_post_weak b ->remaining_post_weak(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site (branch_run g a b s w G)) as Child.
destruct(negb _) in *;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma dec_post_weak k sh e p:unbound_key cursor_keys k=true ->remaining_post_weak p ->remaining_post_weak(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply( unbind_remaining_weak k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(preserve_pending_remaining_weak s);[exact(unshadowed cursor_keys k s s v (proj1(Bool.negb_true_iff _) Good))|exact Pre].
Qed.
Theorem positive_extension_choice_weak:code start=guest_table ->remaining_post_weak insert_choice.
Proof.
intros C;assert(X:remaining_post_weak insert_extension) by(intros s t Here;exact(extension_remaining_weak s t (path_code _ _ C _ _ Here))).
assert(Y:remaining_post_weak insert_branch) by(intros s t _;exact(branch_remaining_weak s t)).
apply if_post_weak;[apply local_post_weak;reflexivity|apply dec_post_weak;[reflexivity|]].
apply seq_post_weak;[apply local_post_weak;reflexivity|apply seq_post_weak;[apply local_post_weak;reflexivity|]].
apply if_post_weak;[apply local_post_weak;reflexivity|apply if_post_weak;assumption].
Qed.
End Remaining.
Lemma copied_remaining_weak {F} (s t:state 64 F):pending_remaining_weak s ->
evaluate(final_level_copy,s)=(None,t) ->inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn [final_level_copy evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "next_level")) as [v|] eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
destruct P as [H|H];[left;unfold inactive,has_word in *|right;unfold remaining_at,local_index,ordered_index in *;rewrite V in H];
cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma tail_remaining_weak {F} (s t:state 64 F):pending_remaining_weak s ->evaluate(insert_tail,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Proof.
intros P E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B & T');destruct(sequence_normal _ _ _ _ T') as (z & C & End).
assert(Keep:same_slots cursor_keys s z).
{ intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];repeat match goal with
|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(framed_sound key q ltac:(reflexivity) st u None Run I)
end;reflexivity. }
destruct(copied_remaining_weak z t (preserve_pending_remaining_weak _ _ Keep P) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame s z "level") in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition cursor_row_weak {F} root (start:state 64 F) p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Lemma cursor_row_decl_weak {F} root (start:state 64 F) key sh e p:
key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->cursor_row_weak root start p ->cursor_row_weak root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site (dec_run key sh e p s v Val Shape)) as R.
destruct(Body _ _ R T) as [H|H];[left;exact(leave_inactive _ _ s z G H)|right].
change(remaining_at(leave_local s z key)"level"<=remaining_at s "level").
rewrite(remaining_frame z (leave_local s z key) "level") by(apply leave_other_local;assumption).
rewrite(remaining_frame s (set_var key v s) "level") in H;try exact H;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem modular_row_progress_weak {F} root (start:state 64 F):
(forall s t,reached root start insert_choice s ->evaluate(insert_choice,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t) ->
cursor_row_weak root start insert_row.
Proof.
intro Choice;repeat(apply cursor_row_decl_weak;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & T).
destruct(sequence_normal _ _ _ _ T) as (v & Select & End).
pose proof(reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ Reset)) as R.
assert(Here:reached root start insert_choice u) by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _) in Reset;[injection Reset as <-|discriminate].
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(tail_remaining_weak v t (Choice _ _ Here Select (or_introl Old)) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level") in H;try exact H;
match goal with |- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(framed_sound name p eq_refl a b None Run I) end end.
Qed.
End Qza86.

Module Qza87.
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
Import Qz977.
Import Qz978.
Import Qz88 Qz42 Qz2d9 Qz2b1 Qz762 Qz761 Qz75d Qz93d Qz99d.
Import Qza83 Qza84 Qza82 Qz924 Qz5f3 Qz2b5.
Import Qza86 Qz2d3 Qz2b0 Qz2.
Import lemmas.
Lemma initial_insert_remaining {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start insertion_tail s ->remaining_at s "level"<=local_index s "klen".
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
unfold remaining_at,local_index,ordered_index;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Lv.
change(w2n((n2w(w2n len):word 64)-n2w 0)%w<=w2n len);rewrite n2w_w2n,WORD_SUB_RZERO;lia.
Qed.
Theorem reached_insert_remaining {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/remaining_at s "level"<=local_index s "klen".
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;right;exact(initial_insert_remaining start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as[Off|Input].
+ exfalso;assert(Z:eval before descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as <-;contradiction end.
+ assert(SiteRow:reached Qz1e.entry_call start insert_row(dec_clock before)).
{ eapply reached_child;[exact At|eapply while_body_run;eassumption]. }
destruct(modular_row_progress_weak Qz1e.entry_call start (positive_extension_choice_weak _ _ (proj1 M)) _ _ SiteRow Run) as[Off|Bound];[left;exact Off|right].
change(remaining_at s "level"<=remaining_at before "level") in Bound.
assert(K:local_index s "klen"=local_index before "klen").
{ unfold local_index,ordered_index;rewrite(framed_sound (strlit "klen") insert_row eq_refl _ _ _ Run I);reflexivity. }
lia.
Qed.
Theorem reached_insert_level_bound {F}(start s:state 64 F) level len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->w2n level<=w2n len.
Proof.
intros M B Site Go L K;destruct(reached_insert_remaining start s M B Site) as[Off|Bound].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- unfold remaining_at,local_index,ordered_index in Bound;rewrite L,K in Bound;cbn [ValWord] in Bound;rewrite ?K in Bound;change(w2n((n2w(w2n len):word 64)-level)%w<=w2n len) in Bound;rewrite n2w_w2n in Bound.
pose proof(WORD_SUB_SUB2 len level) as E;apply(f_equal w2n) in E;rewrite word_sub_w2n in E by(apply WORD_LS;exact Bound);lia.
Qed.
End Qza87.

Module Qza88.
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
Import Qz977.
Import Qz978.
Import Qz88 Qz42 Qz2d9 Qz2b1 Qz762 Qz761 Qz75d Qz93d.
Import Qza83 Qza84 Qza82 Qz924 Qz5f3 Qz2b5.
Import Qza85 Qz3a0 Qz99d Qza87.
Lemma initial_level_shape {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start insertion_tail s ->slot_shape s(strlit "level")=Some One.
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
unfold slot_shape;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv;reflexivity.
Qed.
Theorem reached_insert_level_shape {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->slot_shape s(strlit "level")=Some One.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;exact(initial_level_shape start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
rewrite(shape_checked_sound (strlit "level") insert_row eq_refl _ _ None Run I).
exact(IH (clock start-clock before) ltac:(lia) before At eq_refl).
Qed.
Theorem reached_active_insert_operands {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->insertion_key_operands s.
Proof.
intros M B At Go;destruct(reached_insert_loop_inputs start s M B At) as[Off|(key & len & floor & ptr & size & Cur & K & Kl & P & V & Slice & Cap)].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- pose proof(reached_insert_level_shape start s M B At) as Shape;unfold slot_shape in Shape.
destruct(FLOOKUP(locals s)(strlit "level")) as[v|] eqn:L;[|discriminate];injection Shape as Sh.
destruct(shaped_one v Sh) as[level ->]. exists key,len,level,floor,ptr,size.
exact(conj K(conj L(conj Kl(conj P(conj V(conj Slice(reached_insert_level_bound start s level len M B At Go L Kl))))))).
Qed.
End Qza88.

Module Qza89.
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
Definition internal_insertion_loop {F}(start:state 64 F) h hdr lower:=forall s t hp live kinds node key len ptr size,
reached Qz1e.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "node")node ->
has_word s(strlit "result")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->split_path_pool s h hp live kinds ->
live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem internal_insertion_body {F}(start s t:state 64 F) h hp live kinds node key len ptr size ret hdr lower:
internal_insertion_loop start h hdr lower ->reached Qz1e.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros Body At Nd Pool In Nz Kind Buf Keys Table Run Time;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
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
pose proof(evaluate_clock _ _ _ _ Run)as Clock;cbn[leave_local set_locals clock]in Time.
destruct(Body entry u hp live kinds node key len ptr size Site N eq_refl eq_refl eq_refl Pool In Nz Kind Buf Args Table Loop ltac:(lia))as(r & R & Ready & Tab).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qza89.

Module Qza8a.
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
Import Qza80 Qza7e Qz2ce Qz75b Qz75d Qz55 Qz56.
Theorem framed_stored_interior_tail (track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->indexed_child_slot live kinds slot ->
live_child live r ->has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->evaluate(insert_tail,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall root,has_word s(strlit "result")root ->has_word t(strlit "result")root) /\
memory t slot=panSem.Word r /\(forall a,a<>slot ->memory t a=memory s a) /\
forall next child,has_word s(strlit "next_slot")next ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")next /\has_word t(strlit "node")child.
Proof.
intros C P T Low Slot V S R E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E)as(u & Put & Rotate).
destruct((framed_stored_parent_link track) s u h hp live kinds hdr slot r P T Low Slot V S R Put)as(Pu & Tu & Bu & Loc & _ & Cell & Away).
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl u t None ltac:(rewrite(evaluate_code_invariant _ _ _ _ Put);exact C) Rotate)as Obs.
pose proof(f_equal fst Obs:memory t=memory u)as Mem;pose proof(f_equal snd Obs:globals t=globals u)as Gl.
pose proof(evaluate_invariants _ _ _ _ Rotate)as(D & _ & BE & _);destruct(split_read_frame u t h hp live kinds Mem Gl D BE)as(Pt & Bt).
split;[exact(Pt Pu)|split;[apply((transport_index_table_frame track) u t hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[intros k l Buf;exact(Bt _ _(Bu _ _ Buf))|split]]].
- intros root Old;unfold has_word;rewrite(framed_sound(strlit "result")rotate_cursor eq_refl _ _ _ Rotate I),Loc;exact Old.
- rewrite Mem;split;[exact Cell|split;[exact Away|]];intros next child Ns Nc;apply(rotate_child u t next child);[unfold has_word;rewrite Loc;exact Ns|unfold has_word;rewrite Loc;exact Nc|exact Rotate].
Qed.
Definition stored_interior_tail {F} := @framed_stored_interior_tail true F.
End Qza8a.

Module Qza8b.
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
Import Qza80 Qz99e Qz75f.
Lemma indexed_slot_structural live kinds a:indexed_child_slot live kinds a ->structural_cell kinds live a.
Proof. intros(n & In & [(K & ->)|(K & i & Small & ->)]);exists n;split;[exact In|right;rewrite K;reflexivity|exact In|right;rewrite K;exists i;auto]. Qed.
Theorem framed_running_branch_slot_frame (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->
has_word t(strlit "go")(n2w 1) ->forall a,indexed_child_slot live kinds a ->memory t a=memory s a.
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
intros On a Slot;destruct Arm as[(Done & _)|(i & Small & Active & NextS & NextN & Valid & Mem)].
- assert(ExitOff:has_word(leave_local s z(strlit "k"))(strlit "go")(n2w 0))by(apply leave_word;[discriminate|exact Done]);unfold has_word in ExitOff,On;pose proof(eq_trans (eq_sym ExitOff) On)as Bad;discriminate Bad.
- change(memory z a=memory s a);rewrite Mem.
destruct(invalidate_footprint en u node C Ne W)as(_ & Away).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(live_cache_disjoint (w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia) Blocks In(indexed_slot_structural _ _ _ Slot))as Out.
apply Away;unfold cache_cell in Out;tauto.
Qed.
End Qza8b.

Module Qza8c.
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
Import Qza8a Qza80 Qza8b.
Theorem framed_indexed_interior_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")oldslot ->has_word s(strlit "result")root ->indexed_child_slot live kinds oldslot ->memory s oldslot=Word node ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_row,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "result")root /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")slot /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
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
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct((framed_stored_interior_tail track) z fin h hp live kinds hdr oldslot node C Pz Tz Low Parent(or_intror In)(proj1 Sz)R Tail)as(Pf & Tf & Bf & Result & Cell & Away & Select).
split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ (proj2 Sz))|]]]].
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i & Small & On & S & Ch & Valid)].
- left;repeat(apply leave_word;[discriminate|]);exact(Go _ Done).
- assert(Before:memory z oldslot=Word node).
{ rewrite((framed_running_branch_slot_frame track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice On oldslot Parent);exact Old. }
assert(Mem:forall a,memory fin a=memory z a)by(intros a;destruct(decide(a=oldslot))as[->|Other];[rewrite Cell,Before;reflexivity|exact(Away _ Other)]).
destruct(Select _ _ S Ch)as(Sf & Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition indexed_interior_branch_row {F} := @framed_indexed_interior_branch_row true F.
End Qza8c.

Module Qza8d.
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
Definition indexed_interior_insert_loop {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds root slot child key len level ptr size,
reached Qz1e.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->
has_word s(strlit "result")root ->has_word s(strlit "slot")slot ->has_word s(strlit "node")child ->memory s slot=Word child ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->live root ->live_child live child ->indexed_child_slot live kinds slot ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem indexed_branch_root_loop {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_interior_insert_loop start h hdr lower ->
reached Qz1e.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->has_word s(strlit "slot")(n2w 0) ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Low Later At Go Slot N Pool Table In Kind Nz Buf Keys Bound E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_root_branch_row start(dec_clock s)u h hp live kinds hdr node key len level ptr size M Site Pool In Kind Nz N Slot Buf Keys Bound Low Table Row)as(P & T & KeyB & Result & Act).
destruct Act as[Off|(i & Small & On & Sl & Nd & Ch)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists node;split;[exact Result|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))|exact T]].
+ assert(Next:reached Qz1e.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=slot_address node i)in *;set(child:=theWord(memory u slot))in *.
apply(Later u t hp live kinds node slot child k l lev v n Next On Result Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact In|exact Ch|exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qza8d.

Module Qza8e.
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
Theorem assigning_retained_index_leaf {F}(start s t:state 64 F) h hp live kinds hdr key len level dst:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
has_word t dst hp /\retained_path_root s t h hp live kinds hp leaf_block /\sponge_block_table t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[ptr|],(FLOOKUP(locals s)(strlit "vlen")) as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr") ltac:(cbn;tauto)) as(p & Pt);destruct(Sc(strlit "vlen") ltac:(cbn;tauto)) as(l & Vl).
pose proof(split_buffer_suffix s h hp live kinds key len level Buffer Bound)as Suffix.
destruct(returning_leaf_constructor start entry z h hp live kinds hdr (key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R & _ & Tab & _).
destruct(split_allocated_leaf start entry z h hp live kinds (key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & Pz & Bz).
subst v;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply retained_fresh_root;[exact Pool|exact Pz|exact Bz]|exact Tab]].
Qed.
End Qza8e.

Module Qza8f.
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
Lemma indexed_child_slot_inherited (live more:word 64->Prop)(kinds ks:word 64->trie_block_kind) slot:
(forall n,live n ->more n /\ks n=kinds n) ->indexed_child_slot live kinds slot ->indexed_child_slot more ks slot.
Proof. intros Grow(n & In & Cases);destruct(Grow n In)as(M & K);exists n;rewrite K;auto. Qed.
Theorem indexed_interior_null_row {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\path_returned_root t h root /\sponge_block_table t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table E.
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
destruct Args as(K & Len & Lv & _).
destruct(assigning_retained_index_leaf start en z h hp live kinds hdr key len level(strlit "r") M Base Leaf Pool Buf Low Table K Len Lv Bound Choice)as(R & (nh & more & ks & Pz & Fresh & _ & Grow & _) & Tz).
assert(Kept:forall k w,framed k (panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")null_leaf_args)=true ->has_word en k w ->has_word z k w).
{ intros k w Fr H;unfold has_word;rewrite(framed_sound k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(stored_interior_tail z fin h nh more ks hdr slot hp C Pz Tz Low(indexed_child_slot_inherited _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End Qza8f.

Module Qza90.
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
Import Qz9c0 Qza53 Qza33.
Theorem retained_leaf_split_end {F}(start s t:state 64 F) h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
destruct(tail_retained_extension start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R & P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qza90.

Module Qza91.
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
Import Qz9bf Qz9c0 Qz997 Qz996 Qz1c5.
Import Qz9c1 Qza90 Qza33.
Theorem retained_leaf_split_binding {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & ChildKind & Grow & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
destruct(retained_leaf_split_end start after u h next more ks ek pl hp ret M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) Live X Y Z End)as(r & k & R & nh & final & tags & Pf & Member & Kr & Grow2 & Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1 & K1);destruct(Grow2 n V1)as(V2 & K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End Qza91.

Module Qza92.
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
Import Qz9c3 Qza91 Qza33.
Theorem retained_leaf_prefix {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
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
destruct(retained_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r & kind & R & nh & more & ks & Pf & In & Kind & Grow & Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End Qza92.

Module Qza93.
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
Theorem pool_node_change_with_result {F}(s t:state 64 F) h hp live kinds node offsets p outcome:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)) ->
evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(trie_graph_assertion kinds live)(memory t) ->
writes_within(node_changed node offsets)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros(out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & Graph & Paths & Keys) In Off Run G Post W.
pose proof(w2n_lt hp) as Lim.
assert(InNode:forall a,node_changed node offsets a ->live_node_cell live kinds a).
{ intros a(i & I & ->);destruct(Off i I) as(Size & Safe);exact(proj1(node_offset_frame live kinds (w2n hp) node i ltac:(lia) Blocks In Size Safe)). }
split.
- destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia) Blocks In Off Paths Keys Run W) as(New & High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch) as(x & Ix & Le & _);specialize(Above x Ix);rewrite frame_slot_offset in Le by lia;lia].
- intros k l ((Slice & Disj) & Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(frame_key_slice s t p outcome k l(w2n hp)(node_changed node offsets) Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End Qza93.

Module Qza94.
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
Import Qza93 Qza33 Qz9b9.
Theorem retained_matched_leaf {F}(s t:state 64 F) h hp live kinds n ptr len ret:
code s=guest_table ->split_path_pool s h hp live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\retained_path_root s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz9ab.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz378.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(pool_node_change_with_result s t h hp live kinds n [48;56] leaf_probe _ Pool In Offs E G Post W)as(Pt & Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End Qza94.

Module Qza95.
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
Theorem insert_retained_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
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
- injection Run as -> <-;exists node,leaf_block;exact(retained_matched_leaf en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Args:has_word mid(strlit "ek")ek /\has_word mid(strlit "el")el /\has_word mid(strlit "rk")rk /\has_word mid(strlit "rl")rl /\has_word mid(strlit "vptr")ptr /\has_word mid(strlit "vlen")size)by(unfold has_word;rewrite Loc;auto 7).
destruct Args as(X1 & Y1 & X2 & Y2 & V1 & V2).
destruct(retained_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r & tag & R & nh & more & ks & Pf & Member & Kr & Grow & Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End Qza95.

Module Qza96.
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
Lemma assign_retained_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,has_word t dst r /\retained_path_root s t h hp live kinds r tag.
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
destruct(insert_retained_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & tag & -> & Post).
exists r,tag;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem retained_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_choice,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r tag /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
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
destruct(assign_retained_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Choice) as(r & tag & R & nh & more & ks & Pf & Member & KindR & Grow & Bf).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qza96.

Module Qza97.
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
Theorem indexed_interior_leaf_row {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\path_returned_root t h root /\sponge_block_table t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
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
destruct(retained_leaf_dispatch start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r & tag & R & (nh & more & ks & Pz & Fresh & _ & Grow & _) & Loc).
pose proof(stored_leaf_dispatch_table start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(stored_interior_tail z fin h nh more ks hdr slot r C Pz Tz Low(indexed_child_slot_inherited _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End Qza97.

Module Qza98.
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
Import Qza8a Qza80 Qza7e Qz2ce Qz75b Qza8f.
Definition insertion_parent (live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=
slot=n2w 0 \/(live root /\indexed_child_slot live kinds slot).
Lemma insertion_parent_inherited live kinds more ks root slot:
(forall n,live n ->more n /\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow [Z|(In & S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply indexed_child_slot_inherited;eassumption]]. Qed.
Theorem framed_stored_insert_tail (track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->
live r ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->has_word s(strlit "r")r ->evaluate(insert_tail,s)=(None,t) ->
exists pub,live pub /\has_word t(strlit "result")pub /\split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\
forall next child,has_word s(strlit "next_slot")next ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")next /\has_word t(strlit "node")child.
Proof.
intros C Pool T Low [->|(In & Par)] Live Sl R0 R E.
- destruct(root_insert_tail_frame s t r C Sl R E)as(Res & Mem & Gl & Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _).
destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(Pt & Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((framed_stored_interior_tail track) s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live) Sl R E)as(Pt & Tt & Buf & Root & Cell & Away & Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros [Before|Zero] a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold write_parent_link in *;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(seq_done _ _ _ _ Run)as(u & Put & Rot).
unfold write_parent_link in Put;pose proof(branch_guard s _ (n2w 0)(n2w 0) Sl)as G;rewrite(take_true _ _ _ _ G)in Put;rewrite(assign_from_word _ _ _ _ _ R Put)in Rot;rewrite(rotate_memory _ _ Rot);reflexivity.
Qed.
Definition stored_insert_tail {F} := @framed_stored_insert_tail true F.
End Qza98.

Module Qza99.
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
Import Qz75c Qz999 Qz9a1 Qz99f Qz55 Qz56 Qz2d1 Qza80.
Theorem framed_stored_matched_extension (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->live node ->kinds node=extension_block ->
has_word s(strlit "node")node ->evaluate(extension_matched,s)=(None,t) ->
let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\
live_child live child /\indexed_child_slot live kinds slot /\memory t=memory s /\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(setup_selected_slot false _ s t node slot N(increment_eval s _ node(n2w 48) N)Setup)as(S & V).
destruct(child_setup_link false _ s t node N Setup)as(Mem & R & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(read_only_sound no_reads (@no_reads_sound F) extension_matched eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(P & Buf).
split;[exact(P Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(matched_sets_go s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition stored_matched_extension {F} := @framed_stored_matched_extension true F.
End Qza99.

Module Qza9a.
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
Import Qz9a2 Qz7ab Qz6e3 Qz92f Qz913 Qz911.
Import Qz9a3 Qza2e Qz9ba Qza33 Qz8f3 Qza1 Qz9b9 Qz973.
Definition retained_suffix_update {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached Qz1e.entry_call start split_suffix_body s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->
split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds rk rl ->sponge_block_table s hdr ->
has_word s(strlit "br")br ->has_word s(strlit "child")child ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(split_suffix_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Theorem retained_extension_split_body {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->
reached Qz1e.entry_call start split_extension_body s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
split_buffer s h hp live kinds rk rl ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
evaluate(split_extension_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\retained_path_root s t h hp live kinds hp branch_block /\sponge_block_table t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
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
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(branch_fresh en u hp val Code H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tu:sponge_block_table u hdr)by(apply(sponge_block_table_frame en u hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(split_allocated_branch start en u h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "br")hp /\has_word after(strlit "child")child /\has_word after(strlit "seg")seg /\has_word after(strlit "sl")sl /\has_word after(strlit "rk")rk /\has_word after(strlit "rl")rl /\has_word after(strlit "pl")pl /\has_word after(strlit "vptr")ptr /\has_word after(strlit "vlen")size).
{ unfold after,c,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br & Ch & Se & Sl & K & L & Pf & Pt & Sz).
pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind) Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(live_child live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(live_child live child)in Edge.
destruct(retained_fresh_root en u h hp live kinds _ branch_block Pool New Keep)as(nh & more & ks & Pu & BrLive & BrKind & Grow & Preserve).
assert(NewChild:live_child more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R & (endhp & finlive & finks & Pfin & Mem & Rkind & Grow2 & Last) & Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2 & K2);destruct(Grow2 n V2)as(V3 & K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qza9a.

Module Qza9b.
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
Theorem retained_split_wrap {F}(start s t:state 64 F) h hp live kinds hdr seg pl br:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start extension_wrap s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg pl ->live br ->sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "seg")seg ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
evaluate(extension_wrap,s)=(None,t) ->exists r k,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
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
pose proof(split_extension_table start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(split_allocated_extension start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> & Pz & Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(retained_fresh_root s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t)) in Choice.
rewrite(assign_from_word _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End Qza9b.

Module Qza9c.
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
Theorem retained_extension_mismatch {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->reached Qz1e.entry_call start extension_mismatch s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
evaluate(extension_mismatch,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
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
destruct(retained_extension_split_body start en z h hp live kinds hdr node (key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(split_buffer_suffix s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh & more & ks & Pz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(End:reached Qz1e.entry_call start extension_wrap after) by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(retained_split_wrap start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(split_buffer_prefix s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r & tag & R & (endhp & final & tags & Pfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End Qza9c.

Module Qza9d.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz8c3 Qz1c6.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qza9d.

Module Qza9e.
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

Import Qz66f Qz5ad.
Theorem live_mark_keeps_later_row {F}(s t:state 64 F) owner hp src frontier dst stop size stride later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n heap_limit ->record_offset later+8<=72 ->
leaf_table_slot s owner 8 src ->live_heap_table s frontier src size stride ->table_key_width size ->w2n src+88<=w2n frontier ->stored_record_table s owner dst stop later ->
has_word s(strlit name)key ->evaluate(mark_read_call 8 name,s)=(None,t) ->
stored_record_table t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh (Field & Dh & Later) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(live_heap_table(state_frame s)frontier src size stride)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as ((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord pos size stride cap next hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) (proj2 Bound) ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold gas_cell;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(empty_header_transport s t stop stop dst _ _ _ Later (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply(Frame dst 88);try lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qza9e.

Module Qza9f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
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

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Local Lemma confined_first_mark {F}(s t:state 64 F) owner hp src frontier row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n heap_limit ->
record_offset row+8<=72 ->stored_record_table s owner src frontier row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
globals t=globals s /\leaf_table_slot t owner(record_offset row)src /\
live_heap_table t frontier src (record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off (Slot & Bound & Initial) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size row)(record_stride row) no_segments)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size row)(record_stride row) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & Ready).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D & Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold gas_cell in *;rewrite <-Field.
change(memory(state_frame t)(owner+n2w(record_offset row))%w=memory(state_frame s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size row)(record_stride row) cap (n2w 1) hp key
(n2w 1) rv owner 72 Me Hp ltac:(lia) (proj2 Lim) ltac:(unfold cap;lia) T K V _ Floor ltac:(lia) ltac:(lia) _ Call _ _).
+ left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+ unfold table_outside_segment,segment_apart;pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _);repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+ change(ready_routed_table(state_frame t)src ks ns ord (record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(singleton_ready_routed fin src ks ns ord (record_key_size row)(record_stride row)cap ltac:(unfold cap;lia) Ready).
+ change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
Qed.
Local Lemma confined_first_rows {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists owner hp src frontier, mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\heap_ptr_at after hp /\
leaf_table_slot after owner 8 src /\live_heap_table after frontier src 20 24 /\
forall later,List.In later (List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,stored_record_table after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(mapped_preserved _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(ordered_row_member _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(first_mark_keeps_later_row mark after owner hp src frontier tab stop (Build_record_table 8 20 24 32) later "addr" target
Map G H Low ltac:(lia) Gap (conj Bound(proj2 Limit)) Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
End Qza9f.

Module Qzaa0.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz8c3 Qz1c6.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qzaa0.

Module Qzaa1.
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
Import Qz8dd Qz670 Qz66f.
Import Qz55 Qz675 Qz693 Qz16a Qz9d.
Definition observed_code_row {F}(s:state 64 F) owner tab stop:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot s owner 40 tab /\
live_heap_table s stop tab 52 56.
Lemma code_row_frame_cells {F}(s t:state 64 F) owner tab stop:
code_row_at s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->gas_cell t owner 40=gas_cell s owner 40 ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->code_row_at t owner tab stop.
Proof.
intros(Ts & (Dom & Field) & Fit & Table) Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(empty_header_transport s t stop stop tab _ _ _ Table (N.le_refl _) Addr Header)].
Qed.
Lemma code_row_same_data {F}(s t:state 64 F) owner tab stop:
code_row_at s owner tab stop ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->code_row_at t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(code_row_frame_cells s t _ _ _ R);unfold gas_cell;intros;congruence.
Qed.
Lemma observed_code_same_data {F}(s t:state 64 F) owner tab stop:
observed_code_row s owner tab stop ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
observed_code_row t owner tab stop.
Proof.
intros(Ts & (D & Sl) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End) Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 52 56 7 (2*half) pos next Ready (proj2 Bound) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma code_row_through_storage_key {F}(s t:state 64 F) owner tab stop buf val:
mapped s ->code_row_at s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return val),t) ->code_row_at t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(storage_key_range s t buf val (proj1 M) Buf ltac:(pose proof(w2n_lt owner);lia) E)as(G & Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(code_row_frame_cells s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qzaa1.

Module Qzaa2.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Definition fee_entry f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=fee_entry f||bool_decide(f=strlit "add_sat").
Definition fee_store_ok (a e:exp 64):=match a with
|Op Add [Var Global k;Const i]=>bool_decide(k=strlit "ev")&&
existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&scalar_rhs e
|_=>false end.
Definition foreign_fee_store(p:prog 64):=match p with Store a e=>negb(fee_store_ok a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(excluded_entry foreign_fee_store fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma actual_fee_store (a e:exp 64):fee_store_ok a e=true ->
exists i,List.In i [64;72;184;192] /\a=gas_addr(strlit "ev")i /\scalar_rhs e=true.
Proof.
intro Q;unfold fee_store_ok in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head & Sc);apply Bool.andb_true_iff in Head as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma below_frame_fee_footprint {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->w2n addr<w2n ev ->fee_entry f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
assert(B:i<=192) by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.

Import Qz870.
Definition dispatch_data_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma dispatch_writer_classes f:dispatch_mutates f=true ->fee_entry f=true \/dispatch_data_writer f=true.
Proof.
unfold dispatch_mutates,fee_entry,dispatch_data_writer;cbn [List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qzaa2.

Module Qzaa3.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Definition dispatch_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition dispatch_copy_args:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition dispatch_copy:=Call(Some(None,None))(strlit "memcpy")dispatch_copy_args.
Definition dispatch_copy_mark(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Var Local src;Const n]=>
bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition dispatch_copy_rest:=match List.hd Skip(collect_sites dispatch_alloc_mark dispatch_body) with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>Skip end.
Definition dispatch_alloc_tail:=Seq dispatch_copy dispatch_copy_rest.
Definition dispatch_alloc:=DecCall(strlit "daddr") One(strlit "alloc")[Const(n2w 24)]dispatch_alloc_tail.
Definition dispatch_tail_mark(p:prog 64):=match p with Seq c _=>dispatch_copy_mark c|_=>false end.
Example dispatch_copy_parents:sole_parent dispatch_copy_mark dispatch_alloc_tail /\sole_parent dispatch_tail_mark dispatch_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(excluded_entry dispatch_alloc_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(excluded_entry dispatch_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatch_copy_rest.
Lemma dispatch_copy_dst_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start dispatch_copy s ->exists dst,has_word s(strlit "daddr")dst /\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 dispatch_copy_parents) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq dispatch_copy dispatch_copy_rest) mid dispatch_copy s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 dispatch_copy_parents) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap dispatch_alloc_mark dispatch_alloc_writer_excludes dispatch_alloc_init_excludes
eq_refl eq_refl eq_refl start en dispatch_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold dispatch_alloc in Step;inversion Step;subst;
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Theorem dispatch_copy_separates_scratch {F}(start s:state 64 F) b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start dispatch_copy s ->
Qz81.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At (vs & A & L & Tick) Floor;destruct(dispatch_copy_dst_range start s M Base At)as(dst & D & Bound).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da")) as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ dst 20 addr);try reflexivity;lia.
Qed.
End Qzaa3.

Module Qzaa4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz31e Qz17a Qz3.
Import alignment.
Import Qz86f Qze3 Qz173.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=
if boundary f then true else match n with
|O=>false
|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>direct_writer_check (fun _ _=>false)(fun _ _=>false)(bounded_writers k) body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
boundary f=true ->Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst.
Theorem bounded_writers_sound n:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
bounded_writers n f=true ->Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn [bounded_writers] in Check;
destruct(boundary f) eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
-
destruct(FLOOKUP guest_table f) as[[ps [body sh]]|] eqn:D in Check;[|discriminate].
pose proof(path_code _ _ Code _ _ At) as Cs.
pose proof Enter as(vs & A & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs D Lookup) as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(direct_writer_footprint (fun _ _=>false)(fun _ _=>false)(bounded_writers n) body _ addr Check).
+ intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape (reached_trans _ _ _ _ _ _ Inside Visit) Call Good Entry).
+ intros a e st dst v Visit Bad;discriminate Bad.
+ intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End Qzaa4.

Module Qzaa5.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Definition dispatch_call_site site f:=if decide(f=strlit "memcpy") then dispatch_copy_mark site else true.


Lemma dispatch_copy_exact site:dispatch_copy_mark site=true ->site=dispatch_copy.
Proof.
intros Q;unfold dispatch_copy_mark in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn & K) & S) & N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition dispatch_remaining_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma dispatch_remaining_class f:dispatch_data_writer f=true ->f<>strlit "memcpy" ->dispatch_remaining_writer f=true.
Proof.
unfold dispatch_data_writer,dispatch_remaining_writer;cbn [List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true) by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End Qzaa5.

Module Qzaa6.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition account_queries:=List.map strlit ["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End Qzaa6.

Module Qzaa7.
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
Import Qz623 Qz16a Qz8c Qz156 Qz86.
Import extra.
Lemma memcpy_call_writes {F}(s:state 64 F) de se le dst size addr:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=w2n addr ->all_writes_safe addr (copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(reach_first _ _ _ _ R) as[(<- & <-)|(b & u & Edge & Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick) end.
cbn [OPT_MMAP] in Args;rewrite D,Len in Args;destruct(eval s se)as[v|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(memcpy_reached_writes en dst size addr eq_refl eq_refl Fit Cap) as(Word & Byte) end.
destruct q;cbn [single_write_safe];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem storage_key_reached_writes {F}(s:state 64 F) buf addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n addr ->table_writes_separate (function_body guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;change(all_writes_safe addr(Seq storage_key_copy1(Seq storage_key_copy2 storage_key_return))s).
apply safe_write_seq;[exact(memcpy_call_writes s (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)) buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity) ltac:(lia))|].
intros u One;pose proof(Qz86.globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One) as G.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
apply safe_write_seq;[|intros v Two;apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(memcpy_call_writes u _ _ _ (buf+n2w 20)%w 32 addr Cu);[apply gas_address_eval;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite frame_slot_offset by lia;lia].
Qed.
End Qzaa7.

Module Qzaa8.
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
Import Qz622 Qz42.
Import list.
Definition field_source {F}(s:state 64 F) src key:=eval s(Var src key).
Definition field_words {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,
width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma misses_packed_words (words:list(word_lab 64)) dst addr:
w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn [list.LENGTH] in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with (n2w 8:word 64).
rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields (base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=
match p with
|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>
bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail
|panLang.Return _=>true|_=>false end.
Lemma packed_fields_separate {F} base size width p:
packed_fields base size width p=true ->forall(s:state 64 F) ptr addr,
has_word s base ptr ->field_words width s ->w2n ptr+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn [packed_fields] in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1] end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq & Fit) & Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|] eqn:Width in Fit;[|discriminate Fit] end.
apply N.leb_le in Fit;apply safe_write_seq.
- apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _ (Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst)) in D;rewrite(increment_eval _ _ _ _ Ptr) in D;injection D as <-;
rewrite <-(n2w_w2n i) end.
apply misses_packed_words;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(store_keeps_bindings _ _ _ _ E) as(L & G).
apply(IHp2 Tail u ptr addr);[unfold has_word;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn [eval];rewrite L || rewrite G;exact(Fields _ _ _ value W).
Qed.
End Qzaa8.

Module Qzaa9.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qzaa8 Qz622 Qz3de Qz173 Qz4e8 Qze3 Qz870.
Import list.
Import extra.
Definition acct_fields:=(match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition acct_width (src:varkind)(key:varname):option N:=match src with
|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash") then Some 1 else None
|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 acct_width acct_fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition acct_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(excluded_entry acct_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry acct_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition acct_decl_params:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP guest_table(strlit "acct_new")=Some(acct_decl_params,(function_body guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma account_inputs {F}(s:state 64 F) args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->
exists (nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce /\FLOOKUP ls(strlit "balance")=Some balance /\FLOOKUP ls(strlit "code_hash")=Some hash /\
shape_of nonce=One /\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [acct_decl_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Local Opaque acct_fields function_body guest_table evaluate.
Theorem account_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->global_word start(strlit "empty_trie_root") ->
reached Qz1e.entry_call start site s ->calls_here site(strlit "acct_new")args ->
Qz81.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_declaration L) as ->.
destruct(account_inputs _ _ _ _ _ C L) as(nonce & balance & hash & N & B & H & Sn & Sb & Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz1e.entry_call start(function_body guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap acct_alloc_mark (proj1 account_alloc_writers)(proj2 account_alloc_writers) eq_refl eq_refl eq_refl start en (function_body guestFn_acct_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
pose proof(reached_global_word _ _ _ _ _ Site Trie) as TE.
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]acct_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 56) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(global_word_after _ st _ _ (strlit "empty_trie_root") TE E) as(zero & Z) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 56:word 64)) with 56 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(packed_fields_separate _ _ _ _ account_fields_fit st hp addr) end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold acct_width in Width;unfold field_source in Read.
destruct src.
+ cbn [eval set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
* injection Width as <-;change(FLOOKUP ls(strlit "balance")=Some val) in Read;rewrite B in Read;injection Read as <-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
* destruct(_ || _)%bool eqn:Name in Width;[injection Width as <-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key;
[change(FLOOKUP ls(strlit "nonce")=Some val) in Read;rewrite N in Read;injection Read as <-;destruct(shaped_one _ Sn) as(w & ->)
|change(FLOOKUP ls(strlit "code_hash")=Some val) in Read;rewrite H in Read;injection Read as <-;destruct(shaped_one _ Sh) as(w & ->)];reflexivity.
+ destruct(decide(key=strlit "empty_trie_root")) as[->|Diff];[injection Width as <-|discriminate Width].
cbn [eval set_var set_locals globals] in Read;rewrite Z in Read;injection Read as <-;reflexivity.
Qed.
End Qzaa9.

Module Qzaaa.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma account_data_split f:account_writer f=true ->f=strlit "acct_new" \/ f=strlit "sk_make" \/ account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End Qzaaa.

Module Qzaab.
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
Import Qz35 Qz9c Qz26 Qz9d Qz913.
Lemma reached_nibble_chunk {F} d p:nibble_chunk d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(b & u & Step & More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr) end;try eassumption;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(nibble_address_eval s dst x k D X) as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8) in Eq;lia.
+ intros t Put;pose proof(proj1(byte_write_range _ _ _ _ _ _ _ A B Put)) as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
Lemma reached_nibble_loop {F} dst size addr full d p:
nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->
forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size -> has_word s(strlit "out")dst ->
all_writes_safe addr (While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x) as rem;revert x Heqrem.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_nibble_chunk d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(byte_assign_exit p Ordinary (dec_clock s) _ _ B) as Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem nibble_reached_writes {F}(s:state 64 F) dst n addr:
has_word s(strlit "out")dst ->has_word s(strlit "n") n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=w2n addr ->table_writes_separate(function_body guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr) as Max;apply writes_safe_separate;intros q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(DS:has_word en(strlit "out")dst) by(unfold has_word,en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,has_word,en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply safe_write_seq;[| |exact More].
- exact(reached_nibble_loop dst(w2n n)addr true 4 nibble_four_body (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) Beyond 0 en ltac:(lia) Cur DS).
- intros mid Wide;destruct(nibble_loop_writes true 4 nibble_four_body (w2n n)dst (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) 0 en mid ltac:(lia) Cur DS Wide) as(x & Bound & C & DM & _).
apply safe_write_seq.
+ apply(reached_nibble_loop dst(w2n n)addr false 1 nibble_one_body (proj2 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) ltac:(lia) Beyond x mid Bound C DM).
+ intros z End;apply safe_simple_write;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End Qzaab.

Module Qzaac.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Definition nibble_buffer:=strlit "mpt_nib_scratch".
Example nibble_global_sources:
forallb(excluded_entry (foreign_buffer_update nibble_buffer 64)(fun _=>true))(functions guestAst)=true /\
(forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)init_only)(functions guestAst)=true) /\
forallb(entry_ok nibble_buffer writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition trie_key_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global nibble_buffer].
Definition invalid_key_copy(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>
bool_decide(f=strlit "key_to_nibbles") &&negb(match args with [Var Local key;Const n;Var Global buf]=>
bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=nibble_buffer)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(excluded_entry invalid_key_copy dispatch_member)(functions guestAst)=true /\
excludes_site invalid_key_copy dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached dispatch_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
_ _ _ _ C (proj2 dispatch_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz23.
Local Opaque guestAst.
Theorem initialized_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz81.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(reached_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qzaac.

Module Qzaad.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz610 Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Definition nested_prepare f:=checked_preparation_members f &&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(excluded_entry reservoir_store nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition after_message_read:=match depth_prepare with Seq _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition depth_message_decl:=Dec(strlit "msg") One (frame_slot 112) after_message_read.
Example depth_message_origin:depth_prepare=Seq Skip depth_message_decl.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot (strlit "msg") reservoir_store nested_prepare after_message_read=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque after_message_read.
Lemma reservoir_message_read {F}(en s:state 64 F) ev msg:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
reached depth_prepare en save_reservoir s ->has_word s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(reach_first _ _ _ _ At) as[(Bad & _)|(a & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(other & mid & Edge' & _)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(b & v & Step & Tail)];[discriminate Bad|].
unfold depth_message_decl in Step;inversion Step;subst.
pose proof(frame_slot_read en ev 112 msg E D Cell) as Read.
match goal with R:eval en _=Some _ |- _=>rewrite Read in R;injection R as <- end.
unfold has_word;rewrite(scoped_slot_sound (strlit "msg") reservoir_store nested_prepare nested_reservoir_exclusion
after_message_read reservoir_message_scope (set_var(strlit "msg")(ValWord msg)en) s save_reservoir C Tail eq_refl).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem published_message_misses_reservoir_tag {F}(en:state 64 F) ev rec msg:
mapped en ->singleton_root en ev rec ->handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->
(rec+n2w 16)%w<>(msg+n2w 48)%w ->reservoir_tag_separate en ev rec.
Proof.
intros M Root (_ & Cells) V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w) by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(reservoir_message_read en s ev msg (proj1 M)(proj1 Root) D V At) as Local.
unfold has_word in L,Local;rewrite Local in L;injection L as <-;exact Away.
Qed.
End Qzaad.

Module Qzaae.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaad Qz318.
Definition dispatch_mark (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(excluded_entry dispatch_mark nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition dispatch_prefix_frame p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint dispatch_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>dispatch_path b
|Seq a b=>dispatch_path a /\dispatch_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->dispatch_prefix_frame a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma dispatch_path_sound p:dispatch_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [dispatch_path] in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(reach_first _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check) as Off end.
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match depth_prepare with Seq _ (Dec _ _ _ (Dec _ _ _ (Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:dispatch_prefix_frame Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_dispatch_path:dispatch_prefix_frame depth_authorizations ->dispatch_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->dispatch_prefix_frame (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->dispatch_prefix_frame Skip)) /\ (false=false ->dispatch_prefix_frame depth_authorizations)) /\ (false=false ->dispatch_prefix_frame Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.

Theorem original_dispatch_message {F}(en s:state 64 F) ev msg site args:
code en=guest_table ->gas_cell en ev 112=panSem.Word msg ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations ->
reached depth_prepare en site s ->calls_here site(strlit "prepare_dispatch")args ->
gas_cell s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:dispatch_mark site=true).
{ destruct site;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold gas_cell;rewrite(dispatch_path_sound en _ depth_prepare (installed_dispatch_path en _ Auth)
en site s C (reached_root _ _) At Mark);exact Init.
Qed.
End Qzaae.

Module Qzaaf.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaad.
Definition authorization_call f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:invariant_check direct_prepare authorization_call depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")leaves_active depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_message_cell {F}(en:state 64 F) ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev ->
(forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en (ev+n2w 112)%w) by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:preserves_phrase depth_prepare en P depth_authorizations).
{ refine(invariant_check_sound depth_prepare en P Same direct_prepare authorization_call _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold direct_prepare in Q;apply orb_true_iff in Q as[Pure|Q].
+ exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s t r (path_code _ _ (proj1 M) _ _ Visit) E) Prior).
+ pose proof(path_mapped _ _ _ _ M Visit) as Ms.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) depth_keeps_active Visit)) as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)) by exact(eq_trans Global Ev).
destruct(prepare_store_exact p Q) as[Eq|[Eq|Eq]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->;unfold P in *.
* rewrite(store_above _ _ _ _ _ (w2n ev+200) Ms (gas_address_eval s _ ev 200 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* rewrite(store_above _ _ _ _ _ (w2n ev+192) Ms (gas_address_eval s _ ev 192 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* pose proof(reservoir_message_read en s ev msg (proj1 M) Ev Dom Value Visit)as Local.
destruct(gas_cell s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Local) (frame_slot_read s ev 72 w Active D W) E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n) in Eq;unfold addr in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64) with 18446744073709551616 in *;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold authorization_call in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(path_code _ _ (proj1 M) _ _ Visit) as C;pose proof Enter as(vs & _ & L & _).
+ assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(function_body guestFn_set_delegation,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *;unfold P in *;rewrite(run_memory_cell _ st addr C (Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _) ltac:(vm_compute;reflexivity) r t E);exact Prior.
+ assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) t r C E) Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End Qzaaf.

Module Qzab0.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Definition deleg_body:=function_body guestFn_set_delegation.
Definition code_key:=strlit "code".
Definition code_addr (i:N):exp 64:=if i=?0 then Var Local code_key else increment code_key(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(code_addr i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[code_addr 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition code_copy:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition publish_code:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local code_key;Const(n2w 23)].
Definition copy_tail:=Seq code_copy publish_code.
Definition third_tail:=Seq(prefix_byte 2 0)copy_tail.
Definition second_tail:=Seq(prefix_byte 1 1)third_tail.
Definition first_tail:=Seq(prefix_byte 0 239)second_tail.
Definition code_alloc:=DecCall code_key One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition alloc_code_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=code_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition code_addr_mark i(e:exp 64):=match e with
|Var Local k=>bool_decide(k=code_key)&&(i=?0)
|Op Add [Var Local k;Const w]=>bool_decide(k=code_key)&&bool_decide(w=n2w i)
|_=>false end.
Definition byte_mark i n(p:prog 64):=match p with StoreByte e(Const v)=>code_addr_mark i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f [e;_;Const n]=>bool_decide(f=strlit "memcpy")&&code_addr_mark 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition seq_mark(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:
forallb(excluded_entry alloc_code_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_code_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:
sole_parent(seq_mark(byte_mark 0 239))code_alloc /\sole_parent(seq_mark(byte_mark 1 1))first_tail /\
sole_parent(seq_mark(byte_mark 2 0))second_tail /\sole_parent(seq_mark copy_mark)third_tail /\
sole_parent(byte_mark 0 239)first_tail /\sole_parent(byte_mark 1 1)second_tail /\
sole_parent(byte_mark 2 0)third_tail /\sole_parent copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,has_word s code_key dst /\w2n dst+24<=scratchStart.
Lemma allocated_code_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 header_parents) C At eq_refl) as(en & Alloc & Step).
pose proof(source_selected_heap alloc_code_mark (proj1 allocation_sources)(proj2 allocation_sources)
eq_refl eq_refl eq_refl start en code_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold code_alloc in Step;inversion Step;subst;
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.

Import Qz26.
Section Header.
Context {F:Type}(start:state 64 F).
Definition reached_buffer p:=forall s,reached Qz1e.entry_call start p s ->code_buffer s.
Context(C:code start=guest_table).
Lemma right_buffer m a b:sole_parent m (Seq a b) ->m b=true ->a<>b ->
nested_stride code_key a=Some 0 ->reached_buffer(Seq a b) ->reached_buffer b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
destruct(Buf en Visit)as(dst & D & End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(nested_stride_sound _ _ _ Fr en _ D) as Keep;rewrite H,(proj1 WORD_ADD_0) in Keep;exact Keep end.
Qed.
Lemma left_buffer m a b:sole_parent m (Seq a b) ->m a=true ->a<>b ->
reached_buffer(Seq a b) ->reached_buffer a.
Proof.
intros Parents Mark Ne Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma reached_header_buffers:mapped start ->base_addr start=n2w sourceBase ->
reached_buffer(prefix_byte 0 239) /\reached_buffer(prefix_byte 1 1) /\reached_buffer(prefix_byte 2 0) /\reached_buffer code_copy.
Proof.
intros M Base;destruct header_parents as(P0 & P1 & P2 & P3 & A & B & D & E).
assert(First:reached_buffer first_tail) by(intros s R;exact(allocated_code_range start s M Base R)).
assert(Second:reached_buffer second_tail) by(exact(right_buffer _ _ _ P1 eq_refl ltac:(discriminate) eq_refl First)).
assert(Third:reached_buffer third_tail) by(exact(right_buffer _ _ _ P2 eq_refl ltac:(discriminate) eq_refl Second)).
assert(Copy:reached_buffer copy_tail) by(exact(right_buffer _ _ _ P3 eq_refl ltac:(discriminate) eq_refl Third)).
repeat split;first[exact(left_buffer _ _ _ A eq_refl ltac:(discriminate) First)|
exact(left_buffer _ _ _ B eq_refl ltac:(discriminate) Second)|
exact(left_buffer _ _ _ D eq_refl ltac:(discriminate) Third)|
exact(left_buffer _ _ _ E eq_refl ltac:(discriminate) Copy)].
Qed.
End Header.
End Qzab0.

Module Qzab1.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qzab0.
Definition header_byte a v:=byte_mark 0 239(StoreByte a v)||byte_mark 1 1(StoreByte a v)||byte_mark 2 0(StoreByte a v).
Lemma marked_left_source {F} mark a b(start s:state 64 F) p:
sole_parent mark (Seq a b) -> mark b=false ->code start=guest_table ->
reached Qz1e.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(recover_sole_parent _ _ _ _ _ Parent C At On)as(en & Visit & Edge).
inversion Edge;subst;congruence.
Qed.
Lemma reached_header_address {F}(start s:state 64 F) a e dst addr: mapped start ->
base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz1e.entry_call start(StoreByte a e)s ->header_byte a e=true ->
eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(reached_header_buffers start (proj1 M) M Base)as(First & Second & Third & Copy).
destruct header_parents as(_ & _ & _ & _ & A & B & D & _).
unfold header_byte in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(marked_left_source _ _ _ _ _ _ A eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ B eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ D eq_refl (proj1 M) At H) as Eq].
all:rewrite Eq in At;injection Eq as -> ->;
first[destruct(First s At)as[buf [Ptr Bound]]|destruct(Second s At)as[buf [Ptr Bound]]|destruct(Third s At)as[buf [Ptr Bound]]].
- change(FLOOKUP(locals s)code_key=Some(ValWord dst)) in Dest;unfold has_word in Ptr;rewrite Ptr in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment code_key(n2w 1))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
- change(eval s(increment code_key(n2w 2))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma reached_code_copy {F}(start s:state 64 F) site args b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz1e.entry_call start site s ->copy_mark site=true ->calls_here site(strlit "memcpy")args ->
Qz81.entry_call s(strlit "memcpy")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs & Args & L & Tick).
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M) At Mark) as ->.
destruct Here as(_ & <-);destruct(reached_header_buffers start (proj1 M) M Base)as(_ & _ & _ & Copy).
destruct(Copy s At)as(buf & Ptr & Bound).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval s _ buf _ Ptr) in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ (buf+n2w 3)%w 20 addr);try reflexivity;
rewrite frame_slot_offset by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
End Qzab1.

Module Qzab2.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz608 Qzab1 Qz329.
Definition account_hash_args:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition account_hash:=Call(Some(None,None))(strlit "keccak256")account_hash_args.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local a;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match function_body guestFn_ws_account_leaf with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq account_hash hash_tail.
Definition hash_bind:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition hash_seq_mark(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>hash_seq_mark b|_=>false end.
Example hash_sources:sole_parent hash_site hash_seq /\sole_parent hash_seq_mark hash_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(excluded_entry hash_bind_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry hash_bind_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition other_dispatch_hash(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma dispatch_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached dispatch_body en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C (proj2 only_dispatch_hash) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Local Opaque hash_tail.
Lemma account_hash_destination {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start account_hash s ->exists dst,has_word s(strlit "h")dst /\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 hash_sources) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq account_hash hash_tail) mid account_hash s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 hash_sources) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap hash_bind_mark (proj1 hash_alloc_sources) (proj2 hash_alloc_sources)
eq_refl eq_refl eq_refl start en hash_bind M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold hash_bind in Step;inversion Step;subst;
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64)) with 32 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(excluded_entry hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site hash_site early_calls a=true ->hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_account_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
hash_site p=true ->reached Qz1e.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Import Qz698 Qz697 Qz414 Qz416 Qz378.
End Qzab2.

Module Qzab3.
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
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem dispatch_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en p s ->calls_here p(strlit "keccak256")args ->Qz81.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(dispatch_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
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
End Qzab3.

Module Qzab4.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzab3 Qzaa4.
Section Calls.
Variables (semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=
if semantic f then true else if bounded_writers spatial write_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=guest_table).
Variable initial:word_lab 64.
Definition tracked_word(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->calls_here site f args ->
preserves_invocation root start tracked_word site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst evaluate.
Lemma tracked_word_frame (s t:state 64 F):memory_globals t=memory_globals s ->tracked_word s ->tracked_word t.
Proof. intros Eq;unfold tracked_word;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem checked_call_frame fuel:forall p f args,call_frame_check fuel f=true ->calls_here p f args ->
preserves_invocation root start tracked_word p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn [call_frame_check] in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ C _ _ At)as Cs.
1,2:pose proof(bounded_writers_sound spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;
unfold tracked_word in *;rewrite(run_memory_cell _ (set_locals ls(dec_clock s))addr Cs Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cs Enter) r t E);exact Prior.
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:preserves_phrase root start tracked_word body).
{ refine(invariant_check_sound root start tracked_word tracked_word_frame pure_statement (call_frame_check fuel) _ IH body Good).
intros q Pure u o z Site In Run _;apply(tracked_word_frame u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Calls.
End Qzab4.

Module Qzab5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Definition empty_sender_call:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition empty_sender_test:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma get_account_shape:function_body guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma empty_sender_call_frame {F}(s t:state 64 F) hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(empty_sender_call,s)=(None,t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold empty_sender_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
cbn [list.LENGTH list.MAP list.ZIP] in Run;destruct(clock s=?0) in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en)) as[[r|] z] eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(empty_account_preserves_older st z hp _ Map Hp Lim E) end.
Qed.
Theorem sender_account_from_optional {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\
lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One))) by(vm_compute;reflexivity).
rewrite(proj1 Map) in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(tx_heap_env_sound(w2n hp)(strlit "get_account_optional") eq_refl args _ ls _ L (dec_clock s) z _ Map
ltac:(exists hp;split;[exact Hp|lia]) Get) as(cur & H & Lo & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
destruct(returning_sequence (If empty_sender_test empty_sender_call panLang.Skip) _ _ _ _ eq_refl Tail) as(u & Test & End).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval u _) in End;[|discriminate End];destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test) as[(flag & _ & _ & Call)| ->];[|intros;reflexivity].
intros a Old;apply(empty_sender_call_frame b u cur (mapped_preserved _ _ _ _ Get Map) H Hi Call);lia.
Qed.
End Qzab5.

Module Qzab6.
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
Example nibble_key_checked:
List.forallb(entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
keeps_key nibble_key after_mpt_calls after_mpt_startup=true /\
keeps_key nibble_key after_mpt_calls message_wrapper=true /\
List.forallb(excluded_entry message_entry_observer before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry message_entry_observer Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma before_wrapper_site {F} a b(s u:state 64 F):code s=guest_table ->
message_entry_observer(Seq a b)=false ->excludes_site message_entry_observer before_database_calls a=true ->
reached(Seq a b)s message_wrapper u ->exists t,evaluate(a,s)=(None,t) /\reached b t message_wrapper u.
Proof.
intros C Off Clean Path;assert(Mark:message_entry_observer message_wrapper=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1(proj2(proj2(proj2 nibble_key_checked)))) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qzab6.

Module Qzab7.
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
Import Qz3ba Qz3b8 Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz616 Qz56 Qz4f5 Qz8dd Qzab4 Qz17a Qz60c Qz479 Qz31e Qze1 Qz55 Qz17b Qz17c Qz61c.
Import Qzab5 Qze0 Qz8e8 Qzab6 Qz8c4 Qz8cc Qze3 Qz81.
Import extra.
Definition account_read_names:=Eval vm_compute in grow_preparation 18 [strlit "get_account"].
Definition account_read_member f:=existsb(fun g=>bool_decide(f=g))account_read_names.
Example account_ts_frame:
forallb(Qz17c.entry_ok(strlit "ts")account_read_member)(functions guestAst)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma code_row_from_account_return {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls val z, extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args /\
lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at z owner tab stop ->code_row_at t owner tab stop.
Proof.
intros M H Hi Run;destruct(sender_account_from_optional s t hp ret M H Hi Run)as(args & ls & val & z & A & L & Get & Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T (Ts & Slot & Fit & Table).
destruct account_ts_frame as(Closed & Full & Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account,s) (proj1 M) Full _ _ Run).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M) Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport z t stop stop tab _ _ _ Table (N.le_refl _) Dom).
intros off Small;unfold gas_cell;rewrite Frame;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzab7.

Module Qzab8.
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
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz17c Qz4a Qz5ad Qz693 Qz1.
Theorem new_environment_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 200 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import Qzab7.
Local Definition ctor (env:bool):=(if env then function_body guestFn_te_new else function_body guestFn_msg_new).


Lemma code_row_older_memory {F}(s t:state 64 F) (hp owner tab stop:word 64):
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(code_row_at s owner tab stop \/observed_code_row s owner tab stop) ->
code_row_at t owner tab stop \/observed_code_row t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:gas_cell t owner 40=gas_cell s owner 40)by(unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts & (D & Field) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End)].
- left;apply(code_row_frame_cells s t owner tab stop Empty G Dom Slot);intros off Small.
unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 52 56 7 (2*half) pos next Ready (proj2 Bound) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 52 56 (2*half) stop Lay End seg len Member);apply Same;lia.
Qed.
End Qzab8.

Module Qzab9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz46 Qz48.
Open Scope N_scope.
Import Qz6e Qz6d Qz10c Qz2 Qz12f.
Local Opaque evaluate.
Import Qz130.
Lemma nonzero_prefix_loop {F} bs (s:state 64 F) p i n :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s (strlit "n") n ->
w2n i+N.of_nat(List.length bs)<=w2n n -> length_bytes s p i bs ->zero_flag bs=n2w 0 ->
checks s (While (fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as [|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;
change (fst zero_parts) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n) in Bound;rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n n)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as [Byte Rest];rewrite (zero_step_result (dec_clock s) p i b P I Byte) in E.
destruct (decide (b=n2w 0)) as [Z|NZ].
+ set (u:=set_var idx_key (ValWord(next_acc i)) (dec_clock s)) in *.
eapply (IH u (next_acc i));[| | | | | |exact E].
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by (pose proof(w2n_lt n);lia);lia.
* eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
* subst b;exact Nonzero.
+ injection E as <- <-;reflexivity.
Qed.
Theorem is_zero_bytes_nonzero_prefix {F} (s t:state 64 F) p n bs v :
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
N.of_nat(List.length bs)<=w2n n -> length_bytes s p (n2w 0) bs ->zero_flag bs=n2w 0 ->
evaluate(zero_bytes,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert (H:checks s zero_bytes (fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply checks_dec;intros i [= <-];apply checks_seq.
set (st:=set_var idx_key (ValWord(n2w 0)) s).
assert (V:has_word st (strlit "p") p /\ has_word st idx_key (n2w 0) /\ has_word st (strlit "n") n).
{ unfold st,has_word,idx_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as (P' & I & L');intros r u R;pose proof (nonzero_prefix_loop bs st p (n2w 0) n P' I L' Width (length_bytes_data s st _ _ _ eq_refl eq_refl eq_refl Bytes) Nonzero r u R) as Post.
destruct r as [res|];[destruct res;exact Post|];contradiction. }
exact (H _ _ E).
Qed.
End Qzab9.

Module Qzaba.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Lemma no_code_dispatch_memory {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in Run;injection Run as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold Qz1.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as _ <-;reflexivity.
Qed.
End Qzaba.

Module Qzabb.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Definition lookup_branch:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq (If _ b _) _)=>b|_=>panLang.Skip end.
Definition index_misses {F} (s:state 64 F) addr:=forall (entry last:state 64 F) rv,
memory_globals entry=memory_globals s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma missed_lookup_memory {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as _ <-;exact Safe.
Qed.
Import Qzaba Qz56.
Definition lookup_suffix:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Lemma lookup_suffix_memory {F}:@preserves_data F lookup_suffix.
Proof. apply(read_only_sound no_reads no_reads_sound);reflexivity. Qed.
Lemma missed_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_memory entry u addr o M eq_refl Miss P) as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzabb.

Module Qzabc.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3d2 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qzabb Qz362 Qz1c4 Qz544.
Definition disable_test:=Cmp Equal (header_load(strlit "msg")168)(Const(n2w 0)).
Definition disabled_arm:=match lookup_branch with DecCall _ _ _ _ (If _ (Seq a _) _)=>a|_=>Skip end.
Lemma disabled_arm_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(disabled_arm,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E.
change(evaluate(If disable_test (Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")]) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s disable_test)as[[[w]| |]|]eqn:T;try solve[injection E as _ <-;reflexivity].
assert(w=n2w 0).
{ unfold disable_test in T;cbn[eval]in T.
destruct(eval s(header_load(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(local_field_pointer s _ _ v R)as(p & P & Read);unfold has_word in P,Msg;rewrite Msg in P;injection P as <-.
rewrite Flag in Read;injection Read as <-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _ <-;reflexivity.
Qed.

Definition selected_index:=match lookup_branch with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma disabled_selected_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(selected_index,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E;change(evaluate(If (Cmp NotEqual (Var Local(strlit "pi"))(Const(n2w 0))) (Seq disabled_arm (Return(Const(n2w 1)))) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _ <-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(disabled_arm,s))as[[exit|] u]eqn:A in E;pose proof(disabled_arm_memory s u msg _ Msg Flag A)as Kept.
+ injection E as _ <-;exact Kept.
+ rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _ <-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _ <-;reflexivity.
Qed.

Import Qzaba Qz56.
Definition installed_index_miss {F}(s:state 64 F) addr:=forall(entry last:state 64 F) rv,
state_frame entry=state_frame s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma guarded_lookup_memory {F} (s t:state 64 F) addr msg r:
mapped s ->has_word s(strlit "ca")addr ->has_word s(strlit "msg")msg ->(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with selected_index in E;set(next:=st)in E end.
destruct(evaluate(selected_index,next))as[q u]eqn:End in E;injection E as _ <-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[selected_index lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _ <-;exact Safe. }
refine(eq_trans (disabled_selected_memory next u msg q _ _ End) Safe).
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold gas_cell;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma guarded_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
assert(Bind:has_word entry(strlit "msg")msg)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(guarded_lookup_memory entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzabc.

Module Qzabd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz46 Qz48.
Open Scope N_scope.
Import Qz6e Qz6d Qz10c Qz2 Qz12f.
Import Qz12e Qz130 Qz41 Qzdd Qz55 Qz56.
Local Opaque evaluate guest_table.
Import Qzab9 Qzabc Qz131 Qz54 Qz130 Qz6e Qz18.
Theorem nonzero_index_prefix {F}(s:state 64 F) addr bs:
code s=guest_table ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->
zero_flag bs=n2w 0 ->installed_index_miss s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=guest_table)by(change(code(state_frame entry)=guest_table);rewrite Eq;exact C).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ rv eq_refl)) Run)
as(args & pc & ls & sh & ret & u & fin & Args & Lookup & Call & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Ce,zero_lookup_args in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(length_bytes_data s b);[exact(f_equal (@memory _ _) Eq)|exact(f_equal (@memaddrs _ _) Eq)|exact(f_equal (@be _ _) Eq)|exact Bytes]. }
assert(P:has_word b(strlit "p")addr /\has_word b(strlit "n")(n2w 18)).
{ split;unfold b,has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(is_zero_bytes_nonzero_prefix b u addr(n2w 18) bs ret (proj1 P)(proj2 P) W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End Qzabd.

Module Qzabe.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz8bc Qz130 Qz6e Qzabd Qzabc Qz5.
Open Scope N_scope.

Definition high_address_bytes (hi:word 64):list(word 64):=
List.map(fun shift=>n2w ((N.shiftr(w2n hi)shift) mod 256))[24;16;8;0].
End Qzabe.

Module Qzabf.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17d Qz911 Qz362 Qz535 Qz54.
Definition byte_result {F}(s t:state 64 F) (dst value:word 64):=forall a,
loaded_byte t a=if decide(a=dst)then Some(w2w value)else loaded_byte s a.
Lemma encode_byte_step {F}(s t:state 64 F) p v off rhs value tail ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->eval s rhs=Some(ValWord value) ->
evaluate(Seq(StoreByte (local_offset_expr(strlit "p") off)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,has_word u(strlit "p")p /\has_word u(strlit "v")v /\byte_result s u (p+n2w off)%w value /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(seq_return_after _ _ _ _ _ (fun a b v R=>byte_assign_exit (StoreByte (local_offset_expr(strlit "p")off)rhs) eq_refl a b _ R) E)as(u & W & End).
pose proof(store_byte_locals _ _ _ _ W)as L.
destruct(scalar_byte_store s u _ _ _ value (local_offset_value s _ off p P) Val W)as[At Other].
exists u;split;[unfold has_word;rewrite L;exact P|split;[unfold has_word;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem encoded_word32 {F}(s t:state 64 F) p v ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
forall a,loaded_byte t a=
if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w (word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w (word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w (word_lsr v 24))else
loaded_byte s a.
Proof.
intros P0 V0 Run;set(s0:=s)in *.
destruct(encode_byte_step s0 t p v 0 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24) _ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity) Run)as(s1 & P1 & V1 & B1 & Tail1).
destruct(encode_byte_step s1 t p v 1 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16) _ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity) Tail1)as(s2 & P2 & V2 & B2 & Tail2).
destruct(encode_byte_step s2 t p v 2 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8) _ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity) Tail2)as(s3 & P3 & V3 & B3 & Tail3).
destruct(encode_byte_step s3 t p v 3 (Var Local(strlit "v")) v _ ret P3 V3 V3 Tail3)as(s4 & P4 & V4 & B4 & Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _ <-;intro a.
change(loaded_byte (empty_locals s4) a)with(loaded_byte s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.

Import Qzabe Qz6e Qz6d.
Lemma shifted_prefix_byte (v:word 64) n:
n2w ((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem word32_prefix {F}(s t:state 64 F) p v ret:
w2n p+4<=dimword 64 ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes v).
Proof.
intros Fit P V Run;pose proof(encoded_word32 s t p v ret P V Run)as Bytes.
cbn[high_address_bytes List.map length_bytes next_acc].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
repeat split.
- exists(w2w (word_lsr v 24):word 8);split.
+ change(loaded_byte t (p+n2w 0)%w=Some(w2w (word_lsr v 24)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 16):word 8);split.
+ change(loaded_byte t (p+n2w 1)%w=Some(w2w (word_lsr v 16)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 8):word 8);split.
+ change(loaded_byte t (p+n2w 2)%w=Some(w2w (word_lsr v 8)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w v:word 8);split.
+ change(loaded_byte t (p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End Qzabf.

Module Qzac0.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzabf Qz17d Qz535.
Lemma word_store_call {F} f body(s t:state 64 F) dst rhs tail ret p v:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=guest_table ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->
evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->
exists en z rv,code en=guest_table /\has_word en(strlit "p")p /\ has_word en(strlit "v")v /\
(forall a,loaded_byte en a=loaded_byte s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma store32_earlier_bytes {F}(s t:state 64 F)p v rv:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->w2n p+4<=dimword 64 ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros P V Fit Run a Earlier;rewrite(encoded_word32 s t p v rv P V Run a).
repeat match goal with |- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite frame_slot_offset in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition aligned_store_guard:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma unaligned_store_guard {F}(s:state 64 F)p:has_word s(strlit "p")p ->w2n p mod 8=4 ->
eval s aligned_store_guard=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[aligned_store_guard eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p (n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem store64_earlier_unaligned {F}(s t:state 64 F)p v ret:
code s=guest_table ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
w2n p mod 8=4 ->w2n p+8<=dimword 64 ->
evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros C P V Off Fit Run a Early;cbv [function_body guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with aligned_store_guard in Run end.
rewrite(unaligned_store_guard s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(word_store_call _ _ s t (Var Local(strlit "p")) (panLang.Shift ast.Lsr (Var Local(strlit "v"))(Const(n2w 32))) _ ret p (word_lsr v 32) store32_lookup C P ltac:(cbn[eval];rewrite V;reflexivity) ltac:(exact Run))
as(en & z & rv & Ce & Pe & Ve & Data & B & Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(word_store_call _ _ u t _ (Var Local(strlit "v")) _ ret (p+n2w 4)%w v store32_lookup Cu (local_offset_value u _ 4 p P) V Tail)
as(en2 & last & rv2 & _ & P2 & V2 & Data2 & B2 & End).
rewrite evaluate_eqn in End;injection End as _ <-.
change(loaded_byte last a=loaded_byte s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite frame_slot_offset by lia;reflexivity).
rewrite(store32_earlier_bytes _ _ _ _ _ P2 V2 ltac:(lia) B2 a ltac:(lia)),Data2.
change(loaded_byte z a=loaded_byte s a);rewrite(store32_earlier_bytes _ _ p (word_lsr v 32) rv Pe Ve ltac:(lia) B a Early);apply Data.
Qed.
End Qzac0.

Module Qzac1.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzac0 Qzabf Qz17d Qz535 Qzabe Qz6e Qz6d.
Lemma high_prefix_frame {F}(s t:state 64 F)p hi:
(forall i,i<4 ->loaded_byte t(p+n2w i)%w=loaded_byte s(p+n2w i)%w) ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s (p+n2w i)%w b ->prefix_byte t (p+n2w i)%w b).
{ intros i b Small (w & R & ->);exists w;split;[change(loaded_byte t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[high_address_bytes List.map length_bytes next_acc];repeat rewrite word_add_n2w.
intros(B0 & B1 & B2 & B3 & _);repeat split.
- exact(One 0 _ ltac:(lia) B0).
- exact(One 1 _ ltac:(lia) B1).
- exact(One 2 _ ltac:(lia) B2).
- exact(One 3 _ ltac:(lia) B3).
Qed.
Theorem address_write_high_bytes {F}(s t:state 64 F)p hi mid lo ret:
code s=guest_table ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
has_word s(strlit "out")p ->has_word s(strlit "hi4")hi ->has_word s(strlit "mid8")mid ->has_word s(strlit "lo8")lo ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(word_store_call _ _ s t (Var Local(strlit "out"))(Var Local(strlit "hi4")) _ ret p hi store32_lookup C P H Run)as(e1 & z1 & r1 & C1 & P1 & V1 & _ & R1 & T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(word_store_call _ _ u1 t _ (Var Local(strlit "mid8")) _ ret (p+n2w 4)%w mid Fn Cu1 (local_offset_value u1 _ 4 p P) M T1)
as(e2 & z2 & r2 & C2 & P2 & V2 & D2 & R2 & T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(word_store_call _ _ u2 t _ (Var Local(strlit "lo8")) _ ret (p+n2w 12)%w lo Fn Cu2 (local_offset_value u2 _ 12 p P) L T2)
as(e3 & z3 & r3 & C3 & P3 & V3 & D3 & R3 & T3).
rewrite evaluate_eqn in T3;injection T3 as _ <-.
apply(high_prefix_frame z1);[|exact(word32_prefix e1 z1 p hi r1 ltac:(clear -Fit;lia) P1 V1 R1)].
intros i Small;change(loaded_byte z3(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply frame_slot_offset;clear -Fit J;lia).
rewrite(store64_earlier_unaligned e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R3 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D3.
change(loaded_byte z2(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
rewrite(store64_earlier_unaligned e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R2 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End Qzac1.

Module Qzac2.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzac0 Qzabf Qz17d Qz535 Qzabe Qz6e Qz6d.
Import Qzac1.
Definition fill_system_address key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma fill_lookup {F}(s:state 64 F) f ps body rt (vs:list(panSem.v 64)) pc ls sh:
FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
pc=body /\ls=FEMPTY |++ list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;auto|discriminate].
Qed.
Theorem fill_address_call_prefix {F} (s t:state 64 F) key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Ptr Align Fit Write;unfold fill_system_address in Write.
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_write_high_bytes en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End Qzac2.

Module Qzac3.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17d Qzf0 Qzac2.
Lemma address_body_range {F}(s t:state 64 F)p ret:
code s=guest_table ->has_word s(strlit "out")p ->w2n p+20<=dimword 64 ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n p) 20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(call_store_range _ _ s t (Var Local(strlit "out")) _ _ ret p (w2n p) 20 store32_lookup C P
(fun u z rv _ Pu B=>st_be32_writes u z p rv (w2n p) 20 Pu ltac:(lia) ltac:(lia) ltac:(lia) B) Run)as(u & Lu & Cu & Wu & Tail).
assert(Pu:has_word u(strlit "out")p)by(unfold has_word;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ u t _ _ _ ret (p+n2w 4)%w (w2n p) 20 Fn Cu (local_offset_value u _ 4 p Pu)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) Tail)as(v & Lv & Cv & Wv & More).
assert(Pv:has_word v(strlit "out")p)by(unfold has_word;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ v t _ _ _ ret (p+n2w 12)%w (w2n p) 20 Fn Cv (local_offset_value v _ 12 p Pv)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) More)as(last & _ & _ & Wlast & End).
exact(writes_in_trans _ _ _ _ _ Wu (writes_in_trans _ _ _ _ _ Wv(writes_in_trans _ _ _ _ _ Wlast(return_writes_in _ _ _ _ _ _ End)))).
Qed.

Theorem address_call_range {F}(s t:state 64 F)key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->writes_in s t (w2n p) 20.
Proof.
intros C Ptr Fit W;unfold fill_system_address in W.
destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_body_range en z p val C eq_refl Fit Call)end.
Qed.
End Qzac3.

Module Qzac4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz3 Qz1 Qz5 Qz4f Qz67 Qze0 Qz86.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz41a Qz8bc Qzac2.
Lemma allocation_memory {F}(s t:state 64 F)key size:
code s=guest_table ->evaluate(allocate_global_bytes key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
exact Mem.
Qed.
Definition signature_word key off (v:word 64):prog 64:=
Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization (key:mlstring):prog 64->Prop:=
| signature_done:signature_initialization key (panLang.Return(Const(n2w 0)))
| signature_store off value tail:off<=24 ->signature_initialization key tail ->
signature_initialization key (Seq(signature_word key off value)tail).
Inductive address_initializations:prog 64->Prop:=
| final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->
address_initializations(Seq(allocate_global_bytes key 32)tail)
| next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->
address_initializations(Seq(allocate_global_bytes key 24)(Seq(fill_system_address key hi mid lo)tail)).
Definition after_address key:prog 64:=match target_suffix key with Seq _ tail=>tail|_=>Skip end.
Lemma installed_address_initializations key:List.In key system_target_globals ->address_initializations(after_address key).
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|
apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End Qzac4.

Module Qzac5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz3 Qz1 Qz5 Qz4f Qz67 Qze0 Qz86.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz41a.
Import Qz159 Qzac2 Qz17d Qzac3 Qzac4 Qz8c Qz4a Qz42 Qz8f.
Lemma signature_range {F} key p plan:signature_initialization key plan ->
forall(s t:state 64 F) ret,code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->
w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(return_writes_in s t _ ret _ _ Run).
- assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ s t _ _ _ ret (p+n2w off)%w (w2n p)32 Fn C (gas_address_eval s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv (w2n p)32 Ce D ltac:(lia) ltac:(lia) ltac:(lia) E) Run)as(u & _ & Cu & B & E).
apply(writes_in_trans _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.

Theorem suffix_earlier_word {F}plan:address_initializations plan ->
forall(s t:state 64 F)ret cursor cell,code s=guest_table ->heap_ptr_at s cursor ->
w2n cursor<=w2n heap_limit ->w2n cell+8<=w2n cursor ->
evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(returning_sequence (allocate_global_bytes key 32) _ _ _ _ eq_refl Run)as(u & Alloc & End).
destruct(allocate_global_layout s u key 32 hp C Heap Limit eq_refl Alloc)as(Room & _ & _ & G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(signature_range key hp tail Signature u t ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C) Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 32)));lia) End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
- destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Run)as(u & Alloc & T).
destruct(returning_sequence (fill_system_address key hi mid lo) _ _ _ _ eq_refl T)as(z & Fill & End).
destruct(allocate_global_layout s u key 24 hp C Heap Limit eq_refl Alloc)as(Room & Upper & _ & G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(address_call_range u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Fill)as B.
assert(Next:heap_ptr_at z(heap_next hp(n2w 24))).
{ unfold heap_ptr_at;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell (eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu) Next Upper ltac:(lia) End),
(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
Qed.
End Qzac5.

Module Qzac6.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qzac2 Qz8f Qz54 Qz8bc Qzabe Qzac1 Qzabc Qzabd Qz130 Qz6e.
Definition address_fill_call key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma installed_address_fill key:List.In key system_target_globals ->
exists hi mid lo tail,target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem fork_target_fill_region {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi mid lo tail before after final,
target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0 /\
reached Qz1e.entry_call start(target_suffix key)before /\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(address_fill_call key hi mid lo,before)=(None,after) /\
reached Qz1e.entry_call start tail after /\evaluate(tail,after)=(Some(panSem.Return ret),final) /\memory_globals t=memory_globals final /\(exists cursor,heap_ptr_at before cursor /\ w2n p+24<=w2n cursor<=w2n heap_limit /\aligned 3 p) /\length_bytes after p(n2w 0)(high_address_bytes hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(installed_address_fill key Member)as(hi & mid & lo & tail & Shape & Z).
assert(Before:reached Qz1e.entry_call start(target_suffix key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(returning_sequence (address_fill_call key hi mid lo) tail v last _ eq_refl Tail)as(after & Write & Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+ exists(heap_next hp(n2w 24));split;[|split;[lia|exact Al]].
unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence.
+ apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(fill_address_call_prefix v after key hp hi mid lo (proj1 Mv) Ptr Al ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Write).
Qed.
End Qzac6.

Module Qzac7.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qzac2 Qz8f Qz54 Qz8bc Qzabe Qzac1 Qzabc Qzabd Qz130 Qz6e.
Import Qzac3 Qzac4 Qzac5 Qzac6 Qz535 Qz7ca Qz159.
Import byte alignment.
Theorem returned_target_prefix {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p /\w2n p+4<=dimword 64 /\length_bytes t p(n2w 0)(high_address_bytes hi) /\zero_flag(high_address_bytes hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(fork_target_fill_region start s t key ret K M Base Enter Run)
as(p & hi & mid & lo & tail & before & after & fin & Shape & Nonzero & Before & Ptr & Fill & At & End & Frame & (hp & H & (Floor & Limit) & Align) & Bytes).
pose proof(path_code _ _ (proj1 M) _ _ Before)as C.
pose proof(address_call_range before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia) Fill)as Write.
assert(Cursor:heap_ptr_at after hp)by(unfold heap_ptr_at;rewrite(proj1 Write);exact H).
pose proof(installed_address_initializations key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(target_suffix key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & Stable) & _) & _) & _).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(run_keeps_key _ _ Closed (_,before) C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(high_prefix_frame after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(suffix_earlier_word tail ShapeTail after fin ret hp (byte_align a) (path_code _ _ (proj1 M) _ _ At) Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(reached_domain _ _ _ _ Enter),(reached_domain _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(Qz7ca.reached_byte_order _ _ _ _ Enter),(Qz7ca.reached_byte_order _ _ _ _ At);reflexivity).
unfold loaded_byte,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.

Theorem prefix_lookup_from_word {F}(s t:state 64 F)p hi:
aligned 3 p ->w2n p+4<=dimword 64 ->code t=guest_table ->
memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->zero_flag(high_address_bytes hi)=n2w 0 ->
installed_index_miss t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(nonzero_index_prefix t p (high_address_bytes hi) C ltac:(change(4<=18);lia));[|exact Flag].
apply(high_prefix_frame s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite frame_slot_offset by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End Qzac7.

Module Qzac8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c7 Qz8be Qz17c ProtectedGlobal Qz8db Qz8b9 Qz8bc Qzac7 Qzabc Qz7ca.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_fork_return {F}(start last:state 64 F):Prop :=
exists before,
evaluate(fst(split_sequence 13 main_body),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(fork_call,before)=(None,last).




Lemma system_fork_frame_with_prefix {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start sys s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table /\
system_fork_return start last.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1e.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
* exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge)).
* exists x;split;[exact Prefix|assumption].
Qed.

Lemma system_fork_frame {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start sys s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros Code At.
destruct(system_fork_frame_with_prefix start s Code At)as(u & v & ret & last & Visit & Run & Frame & Path & C & _).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End Qzac8.

Module Qzac9.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31b Qz4a8 Qz5bd Qz8d9 Qzac8 Qzabc Qz8b9 Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Theorem constructed_system_code_address {F}(start last:state 64 F) msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->has_word last(strlit "target")ptr ->
gas_cell last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qz8d9.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_code_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End Qzac9.

Module Qzaca.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qz7ce Qz170 Qzac9 Qz4a1 Qz50 Qz51 Qz42.
Fixpoint record_store_prefix (key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=
match steps with
| O=>Some p
| S n=>match p with Seq(Store addr _) b=>
match b,fixed_offset key addr with
|Store _ _,_=>None
|_,Some off=>if off <? size then record_store_prefix key size n b else None
|_,_=>None end
| _=>None end end.
Lemma record_store_prefix_sound {F} key size n p q:
record_store_prefix key size n p=Some q ->forall (s last:state 64 F) base rest target,
mapped s ->has_word s key base ->w2n base+size<=dimword 64 ->
follows_route(List.repeat seq_second n++rest)p s target last ->
exists u,reached p s q u /\follows_route rest q u target last /\locals u=locals s /\globals u=globals s /\be u=be s /\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as <-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>idtac end || cbn[record_store_prefix]in Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>destruct(fixed_offset key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off <? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check || discriminate).
destruct(off <? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b & z & [= <-] & Edge & Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);pose proof(evaluate_invariants _ _ _ _ E)as(_ & _ & Byte & _);
pose proof(record_store key size a e off Off Sm F s z None base)as Keep;
destruct(IH _ Red z last base rest target (mapped_preserved _ _ _ _ E M)
ltac:(unfold has_word;rewrite L;exact K) Fit Tail)as(u & Here & End & Loc & Glob & Endian & Mem);
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];
split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]] end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 system_environment_setup=Some system_constructor.
Proof. reflexivity. Qed.
Definition system_address_table_binding:=match record_store_prefix(strlit "m")176 12 Qzac9.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 Qzac9.system_fields=Some system_address_table_binding.
Proof. reflexivity. Qed.

Import Qzab8.
End Qzaca.

Module Qzacb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.
Definition after_environment_route:=List.tl path_after_ext.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::after_environment_route)system_route_mark system_environment_bind system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzacb.

Module Qzacc.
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

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Lemma packet_before_arrays {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->
packet_excludes_arrays out sp fp ks ns ord stride cap.
Proof.
intros ((Lo & Ns & _) & Keys & Nodes & _) Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold outside_array;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.

Lemma created_table_after_packet {F}(s:state 64 F) out sp fp tab stop size stride:
created_table s tab stop size stride ->w2n out+96<=w2n tab ->
destination_table_layout s out sp fp stop tab.
Proof.
intros(_ & _ & Bounds & ks & ns & ord & half & Lay & Head & Empty & Min & _) Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(packet_before_arrays s out sp fp tab ks ns ord (n2w 0) size stride (2*half) Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End Qzacc.

Module Qzacd.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import extra.
Import Qzacc Qz6a4 Qz64a Qz54 Qz4f9.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition warm_steps:=spine_route system_route_mark warm_tail.
Definition warm_result {F}(last:state 64 F) msg:=exists u tab stop,
mapped u /\has_word u(strlit "aa")tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\created_table u tab stop 20 24 /\
destination_table_layout u (msg+n2w 48)%w(n2w 0)(n2w 0)stop tab /\follows_route warm_steps warm_tail u system_route last.
Definition warm_phase {F} ds p:=forall(s last:state 64 F) msg,mapped s ->allocated_region s msg ->
follows_route ds p s system_route last ->warm_result last msg.
Lemma warm_prefix_store {F} e v ds b:Store e v<>b ->@warm_phase F ds b ->
@warm_phase F (seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg (mapped_preserved _ _ _ _ E M)(region_globals _ _ _ (proj2(store_keeps_bindings _ _ _ _ E)) A) Tail)end.
Qed.
Lemma warm_binding {F}:@warm_phase F (binding_tail::warm_steps)(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)warm_tail).
Proof.
intros s last msg Map (tab & fp & sp & Ptr & Ord & End)(q & u & [= <-] & Edge & Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low & Hi & _ & _ & _ & Al & _).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> & stop & New)end;
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(mapped_preserved _ _ _ _ B Map)|];split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply created_table_after_packet with(size:=20)(stride:=24);[exact New|rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem system_fields_warm_table {F}:@warm_phase F system_field_steps system_fields.
Proof. repeat (apply warm_prefix_store;[discriminate|]);apply warm_binding. Qed.

Import Qz8e5 Qz23 Qz4ff Qz31b Qz32b Qz8e4 Qz450 Qz8ae Qz5d5 Qz330 Qz3b8 Qz2ac Qz2db.
Import SourceSemantics.
Theorem reached_system_warm_table input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->warm_result last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_flag_region st _ _ (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
exact(system_fields_warm_table entry last m Mu Region Rest).
Qed.
Import Qz677 Qz6a5 Qz184 Qz159 Qz67.
Definition warm_storage_binding:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition warm_storage_steps:=spine_route system_route_mark warm_storage_binding.
Lemma warm_publish_shape:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))warm_storage_binding /\warm_steps=seq_second::warm_storage_steps.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route warm_steps system_route_mark warm_tail system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma published_system_warm_table {F}(last:state 64 F) msg:
warm_result last msg ->has_word last(strlit "m")msg ->
exists next tab stop,mapped next /\has_word next(strlit "m")msg /\leaf_table_slot next msg 152 tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\
created_table next tab stop 20 24 /\follows_route warm_storage_steps warm_storage_binding next system_route last.
Proof.
intros(u & tab & stop & M & Aa & Base & Low & Created & Layout & Route) Bound.
assert(Msg:has_word u(strlit "m")msg).
{ unfold has_word in *;rewrite <-(lexical_slot _ _ _ _ (strlit "m") u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M) Route);exact Bound. }
rewrite(proj1 warm_publish_shape),(proj2 warm_publish_shape)in Route.
destruct Route as(q & next & [= <-] & Edge & Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(stored_scalar u next _ (Var Local(strlit "aa")) _ (panSem.Word tab) (increment_eval u _ msg(n2w 152) Msg) Aa W)as(Access & Store & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H & Al & Size & Empty).
exists next,tab,stop;split;[exact(mapped_preserved _ _ _ _ W M)|split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(empty_header_transport u next stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qzacd.

Module Qzace.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import extra.
Import Qzacc Qz6a4 Qz64a Qz54 Qz4f9.
Import alignment.
Import Qzacd Qz677 Qz6a5 Qz184 Qz159 Qz67 Qz631 Qz676.
Definition warm_final_fields:=match warm_storage_binding with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route system_route_mark warm_final_fields.
Lemma storage_constructor_shape:warm_storage_binding=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)warm_final_fields /\warm_storage_steps=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Definition warm_owner {F}(s:state 64 F) msg tab hp:=
mapped s /\has_word s(strlit "m")msg /\leaf_table_slot s msg 152 tab /\w2n msg+176<=w2n tab /\created_table s tab hp 20 24.
Lemma warm_owner_transport {F}(s t:state 64 F) msg tab old stop:
warm_owner s msg tab old ->mapped t ->has_word t(strlit "m")msg ->heap_ptr_at t stop ->aligned 3 stop ->
w2n old<=w2n stop<=w2n heap_limit ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/ w2n tab<=w2n a) ->memory t a=memory s a) ->
warm_owner t msg tab stop.
Proof.
intros(_ & _ & (D & Field) & Low & _ & _ & Room & Empty) M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Keep;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(empty_header_transport s t old stop tab _ _ _ Empty ltac:(lia) Dom).
intros off O;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.

Lemma warm_owner_after_storage {F}(s last:state 64 F) msg tab hp:
warm_owner s msg tab hp ->sourceBase<=w2n tab ->
follows_route warm_storage_steps warm_storage_binding s system_route last ->
exists u stop, warm_owner u msg tab stop /\has_word u(strlit "ak")hp /\w2n hp+88<=w2n stop /\follows_route warm_final_steps warm_final_fields u system_route last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room) Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj (proj1 Range) Rest)]];
apply(warm_owner_transport s u msg tab hp stop Own (mapped_preserved _ _ _ _ B M));[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(fresh_table_keeps_cell ent fin hp _ a M Heap (proj2 Room) Bound B)]end end end.
Qed.
Definition before_system_message:=Seq Skip system_route.
Lemma warm_final_shape:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))before_system_message /\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma warm_owner_at_wrapper {F}(s last:state 64 F) msg tab hp ak:
warm_owner s msg tab hp ->has_word s(strlit "ak")ak ->
follows_route warm_final_steps warm_final_fields s system_route last ->
warm_owner last msg tab hp /\leaf_table_slot last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M & Msg & _ & Low & H & Al & Room & _).
rewrite(proj1 warm_final_shape),(proj2 warm_final_shape)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(stored_scalar s _ _ (Var Local(strlit "ak")) _ (panSem.Word ak)(increment_eval s _ msg(n2w 160)Msg) Ak W)as(Access & Written & Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(warm_owner_transport s _ msg tab hp hp Own (mapped_preserved _ _ _ _ W M));[unfold has_word;rewrite L;exact Msg|unfold heap_ptr_at;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import Qz5d5 Qz330 Qz31b.
Import SourceSemantics.
End Qzace.

Module Qzacf.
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
Definition ordinary_heap_site(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new")
|Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty")
|Seq(panLang.Call _ f (Var Local k::_)) _=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set")
|_=>false end.


Example ordinary_init_exclusion:forallb(excluded_entry ordinary_heap_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qzacf.

Module Qzad0.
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
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Theorem new_ordinary_message {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists te,heap_ptr_at s te /\ret=ValWord te /\heap_ptr_at t(heap_next te(n2w 176)) /\
(w2n te<=w2n heap_limit ->w2n te+176<=w2n(heap_next te(n2w 176))).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(memzero_keeps_globals st z _ Ce Clear) as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qz150 Qz4a6 Qz4f9 Qz4fa Qz2e9 Qz4fb Qz776 Qzacf Qz777 Qz2ac.
End Qzad0.

Module Qzad1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785 Qz770.
Import Qz3ab Qz5ba.
Import Qzad0 Qz4a0 Qz4d.
Lemma message_allocation_fits {F}(s t:state 64 F)te ret:
code s=guest_table ->heap_ptr_at s te ->w2n te<=scratchStart ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
w2n te+176<=w2n(heap_next te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(p & Old & Space & Lim & _) end.
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Definition after_message_fields:=List.skipn 12 Qzac9.system_field_steps.
End Qzad1.

Module Qzad2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785 Qz770.

Import Qz631 Qz4f8 Qz3ab Qz7ce Qz170 Qz51 Qz17c Qzab7 Qz50 Qzacd Qzace Qz42 Qz32b.
Import Qz382 Qz1da Qz4a2 Qz63 Qzad1.
Definition preserves_transaction_pointer f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:
forallb(Qz17c.entry_ok(strlit "ts")preserves_transaction_pointer)(functions guestAst)=true /\
keeps_key(strlit "ts")preserves_transaction_pointer message_wrapper=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma reached_byte_order {F} root (start:state 64 F) p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite <-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) end.
Qed.
End Qzad2.

Module Qzad3.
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
Theorem stored_insert_extension {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->reached Qz1e.entry_call start insert_extension s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->has_word s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_extension,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N (K & Len & Lv & P & V) Off Bound Low T E.
destruct(reached_extension_arms start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Site),(reached_domain _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qzad2.reached_byte_order _ _ _ _ Site),(Qzad2.reached_byte_order _ _ _ _ At);reflexivity).
destruct(split_read_frame s en h hp live kinds Mem Gl D BE)as(Pen & Ben).
assert(Te:sponge_block_table en hdr)by(apply(sponge_block_table_frame s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:has_word en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(stored_matched_extension en fin h hp live kinds hdr node (path_code _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_ & _ & _ & R & On & Ns & Nc & Valid & _ & M1 & G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(retained_extension_mismatch start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep (strlit "key") _ ltac:(repeat split;discriminate) K)(Keep (strlit "level") _ ltac:(repeat split;discriminate) Lv)(Keep (strlit "klen") _ ltac:(repeat split;discriminate) Len)
(Keep (strlit "vptr") _ ltac:(repeat split;discriminate) P)(Keep (strlit "vlen") _ ltac:(repeat split;discriminate) V) Se Sl Pl ltac:(rewrite Mem;exact Seg) ltac:(rewrite Mem;exact Size) Bound Short Blen Run)as(r & tag & R & (nh & more & ks & Pf & Hit & Kr & Grow & Buff) & Tf).
destruct(split_read_frame fin t h nh more ks RetMem RetGl D2 B2)as(Pt & Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold has_word;rewrite(framed_sound(strlit "go")extension_mismatch eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+ exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+ apply(sponge_block_table_frame fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End Qzad3.

Module Qzad4.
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
Import Qz97f Qza1.
Import Qz9ba Qz998 Qz90f Qz910 Qz90e Qz90d.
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
Import Qz9a4 Qz9bc Qz9b9 Qz425 Qza29 Qz99a.
Lemma suffix_nibble_index {F}(s:state 64 F)h hp live kinds key len pl name:
split_buffer s h hp live kinds key len ->w2n pl<w2n len ->has_word s name key ->has_word s(strlit "pl")pl ->
exists i,i<16 /\eval s(suffix_byte name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(separated_nibble_data s h hp live kinds key len Buf) _ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(small_nibble_index s (key+pl)%w Byte)as(i & Range & V);exists i;split;[exact Range|].
unfold suffix_byte;rewrite(loaded_address_byte _ _ (key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem framed_stored_split_edge (track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->has_word s(strlit "br")br ->has_word s name child ->evaluate(split_edge idx name,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(pool_branch_attachment s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt & Buf).
destruct(stored_word s t addr(Var Local name)(slot_address br i)child A Ch E)as(_ & _ & Away);destruct(store_keeps_bindings _ _ _ _ E)as(Loc & Gl).
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite frame_slot_offset in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition stored_split_edge {F} := @framed_stored_split_edge true F.
End Qzad4.

Module Qzad5.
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
Theorem retained_old_suffix_wrap {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_old_wrap s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->split_buffer s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->has_word s(strlit "child")child ->
has_word s(strlit "seg")seg ->has_word s(strlit "sal")(sl-pl)%w ->has_word s(strlit "pl")pl ->
evaluate(split_old_wrap,s)=(None,t) ->retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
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
pose proof(split_extension_table start en u h hp live kinds (seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(split_allocated_extension start en u h hp live kinds (seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> & Pu & Bu).
destruct(retained_fresh_root en u h hp live kinds _ extension_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "ex")hp /\has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Ex & Seg2 & Pl2);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(suffix_nibble_index after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i & Small & Idx).
destruct(stored_split_edge after fin h nh more ks hdr br hp i(suffix_byte(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End Qzad5.

Module Qzad6.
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
Theorem retained_new_suffix_leaf {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_leaf_bind s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->split_buffer s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->has_word s(strlit "idx")(n2w i) ->
has_word s(strlit "rk")rk ->has_word s(strlit "kal")(rl-pl)%w ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(split_leaf_bind,s)=(None,t) ->retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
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
destruct(returning_leaf_constructor start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_ & _ & Tu & _).
destruct(split_allocated_leaf start en u h hp live kinds (rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> & Pu & Bu).
destruct(retained_fresh_root en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "lf")hp /\has_word after(strlit "idx")(n2w i))by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Lf & Id);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(stored_split_edge after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End Qzad6.

Module Qzad7.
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
Import Qzad6 Qzad4 Qz9bd Qz9c6 Qz9b9 Qza33 Qz8f3 Qz973.
Theorem retained_new_split_side {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start split_new_side s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->
split_buffer s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(split_new_side,s)=(Some(panSem.Return ret),t) ->ret=ValWord br /\retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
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
destruct(split_terminal_post en u h hp live kinds br (strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh & more & ks & Pf & Member & Kbr & _ & Grow & Keep).
split;[exists nh,more,ks;auto 7|exact(split_terminal_table en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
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
destruct Ops as(BrI & Id & Ki & Ka & PlI & Pi & Vi);exact(retained_new_suffix_leaf start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End Qzad7.

Module Qzad8.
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
Theorem retained_suffix_update_closed {F}(start:state 64 F)h hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->retained_suffix_update start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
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
assert(First:split_path_pool u h hp live kinds /\sponge_block_table u hdr /\forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l).
{ destruct(selected_normal_arm start en u _ _ _ DirAt Direct)as[(_ & Put)|(_ & Skip)].
- destruct(suffix_nibble_index en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i & Small & Id).
destruct(stored_split_edge en u h hp live kinds hdr br child i(suffix_byte(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu & Tu & Keep & _);auto.
- rewrite evaluate_eqn in Skip;injection Skip as <-;auto. }
destruct First as(Pu & Tu & KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in * end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in * end.
assert(Ku:forall k w,framed k direct=true ->has_word en k w ->has_word u k w)by(intros k w Fd H;unfold has_word;rewrite(framed_sound k direct Fd _ _ _ Direct I);exact H).
assert(Second:retained_path_root u z h hp live kinds br branch_block /\sponge_block_table z hdr).
{ destruct(selected_normal_arm start u z _ _ _ WrapAt Wrap)as[(Act & Alloc)|(_ & Skip)].
- exact(retained_old_suffix_wrap start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku (strlit "br") _ eq_refl Be)(Ku (strlit "child") _ eq_refl Ce)(Ku (strlit "seg") _ eq_refl Seg)(Ku (strlit "sal") _ eq_refl Sal)(Ku (strlit "pl") _ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as <-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh & more & ks & Pz & Bz & Kz & Grow & KeepZ) & Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->has_word s k w ->has_word z k w).
{ intros k w Fd Fw Ne H;unfold has_word;rewrite(framed_sound k wrap Fw _ _ _ Wrap I),(framed_sound k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(retained_new_split_side start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf)) Rem Low Tz(K(strlit "br") _ eq_refl eq_refl ltac:(discriminate) Br)(K(strlit "rk") _ eq_refl eq_refl ltac:(discriminate) Rk)(K(strlit "rl") _ eq_refl eq_refl ltac:(discriminate) Rl)(K(strlit "pl") _ eq_refl eq_refl ltac:(discriminate) Pl)(K(strlit "vptr") _ eq_refl eq_refl ltac:(discriminate) P)(K(strlit "vlen") _ eq_refl eq_refl ltac:(discriminate) V)Last)as(R & (nh2 & final & tags & Pf & Bf & Kf & Grow2 & KeepF) & Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1 & X);destruct(Grow2 n H1)as(H2 & Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End Qzad8.

Module Qzad9.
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
Import Qzad3 Qzad8 Qza8b Qza80 Qz99e Qz75f Qza33.
Theorem stored_extension_dispatch {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_choice,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\
forall a,indexed_child_slot live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table E;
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
pose proof(invalidate_reachable_block_table en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 2)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 2)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 2)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_true _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _ (If ?g ?yes (If ?f ?m ?n)) _=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes (If f m n) u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(stored_insert_extension start u z h hp live kinds hdr node key len level ptr size M B(retained_suffix_update_closed start h hdr M B Low) Ext Post In Kind(KeepBuf _ _ Buf) Nu Args Off Bound Low Tu Choice)as[(r & tag & R & Done & (nh & more & ks & Pf & Hit & Kr & Grow & Bf) & Tf)|(R & On & Ns & Nc & Valid & Mem & Gl)].
- left;exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D & _ & BE & _);destruct(split_read_frame u z h hp live kinds Mem Gl D BE)as(Pz & Bz).
assert(Tz:sponge_block_table z hdr)by(apply(sponge_block_table_frame u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(leave_local s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact On]|split;[apply leave_word;[discriminate|exact Ns]|split;[apply leave_word;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(invalidate_footprint en u node C Ne W)as(_ & Away).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(live_cache_disjoint (w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia) Blocks In(indexed_slot_structural _ _ _ Hit))as Out;apply Away;unfold cache_cell in Out;tauto.
Qed.
End Qzad9.

Module Qzada.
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
Theorem indexed_extension_insert_row {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")oldslot ->has_word s(strlit "result")root ->
insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
(exists r,has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr) \/
(let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub /\has_word t(strlit "result")pub /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\split_buffer t h hp live kinds key len /\
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")next /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(stored_extension_dispatch start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r & tag & R & Off & (nh & more & ks & Pz & Hit & Kr & Grow & Bz) & Tz)|(Pz & Tz & Bz & R & On & Ns & Nc & Valid & OldCells)].
- destruct(stored_insert_tail z fin h nh more ks hdr root oldslot r C Pz Tz Low(insertion_parent_inherited _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & _).
left;exists pub;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ Off)|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(stored_insert_tail z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & Bf & Mem & Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_ & Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf & Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End Qzada.

Module Qzadb.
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
Import Qza8a Qza80 Qza8b.
Import Qza8e Qza33 Qz9e0 Qz9b5.
Import Qza8f Qza96 Qza1a Qz9c1.
Import Qza97 Qza8c Qzada Qz9fe Qza4e.
Definition indexed_insert_exit {F}(s:state 64 F)h hdr:=exists r,has_word s(strlit "go")(n2w 0) /\has_word s(strlit "result")r /\path_returned_root s h r /\sponge_block_table s hdr.
Definition framed_indexed_insert_next (track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,
live root /\has_word s(strlit "result")root /\indexed_child_slot live kinds slot /\has_word s(strlit "slot")slot /\
live_child live child /\has_word s(strlit "node")child /\memory s slot=Word child /\has_word s(strlit "go")(n2w 1) /\
split_path_pool s h hp live kinds /\(index_table_frame track) s hdr /\split_buffer s h hp live kinds key len.

Definition indexed_insert_next {F} := @framed_indexed_insert_next true F.
Theorem indexed_interior_insert_row {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live_child live node ->
has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->memory s slot=Word node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
indexed_insert_exit t h hdr \/indexed_insert_next t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(indexed_interior_null_row start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+ exfalso;apply(normal_insert_row_tag s t node(path_code _ _(proj1 M)_ _ Site) N Nz E);exact Tag.
+ left;exists root;exact(indexed_interior_leaf_row start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+ destruct(indexed_extension_insert_row start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub & V & Res & Pf & Tf & Bf & Go & Slot & Nd & Link)].
* left;exact Done.
* right;set(next:=(node+n2w 48)%w)in *;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+ destruct(indexed_interior_branch_row start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf & Tf & Bf & Res & [Off|(i & Small & Go & Slot & Nd & Link)]).
* left;exists root;split;[exact Off|split;[exact Res|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
* right;set(next:=slot_address node i)in *;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qzadb.

Module Qzadc.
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
Theorem indexed_interior_loop_closed {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_interior_insert_loop start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(indexed_interior_insert_row start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r & Off & R & Pr & Tt)|(pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz1e.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH (clock u) ltac:(lia) u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size)))) Fit E Time).
Qed.
End Qzadc.

Module Qzadd.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Import Qz957 Qz282 Qz968 Qz5f3.
Import Qz9f8 Qza21 Qz5d5.
Import Qz9e4 Qz9e7 Qz9f7 Qz9f5 Qz9b1 Qz955.
Import Qza1e Qza7a Qz9da Qz9b5 Qz9b3 Qz3ab.
Definition internal_insertions {F}(start:state 64 F) h hdr lower:=forall s t old,
reached Qz1e.entry_call start insert_set_call s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->encoded_index_paths s h ->
(theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->evaluate(insert_set_call,s)=(None,t) ->lower<=clock t ->
path_replacement t h /\sponge_block_table t hdr.
End Qzadd.

Module Qzade.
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
Import Qza89 Qzadd.
Theorem internal_insertions_from_loop {F}(start:state 64 F)h hdr lower:
mapped start ->internal_insertion_loop start h hdr lower ->internal_insertions start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1e.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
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
destruct(internal_insertion_body start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r & -> & GraphRoot & Tab).
split;[|exact Tab];eapply(path_result_at_writeback _ h r);[| |exact GraphRoot];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qzade.

Module Qzadf.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Import Qz957 Qz282 Qz968 Qz5f3.
Import Qz9f8 Qza21 Qz5d5.
Import Qz9e4 Qz9e7 Qz9f7 Qz9f5 Qz9b1 Qz955.
Import Qza1e Qza7a Qz9da Qz9b3 Qz3ab.
Import Qzadd Qza8d Qzade Qza89 Qza03 Qz973 Qz9b5 Qz9b9 Qz2d1 Qz2b1 Qz7e.
Definition indexed_extension_root_insertion {F}(start:state 64 F) h hdr lower:=forall s t hp live kinds node key len ptr size,
reached Qz1e.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "node")node ->
has_word s(strlit "result")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
End Qzadf.

Module Qzae0.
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
Import Qzadc Qzada Qza8d Qzadf.
Theorem indexed_extension_root_closed {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_extension_root_insertion start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1e.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(indexed_extension_insert_row start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys (N.le_0_l _) Low Table Row)as[(r & Off & R & Ready & Tab)|(pub & Member & R & P & T & KeyB & On & Sl & Nd & Ch)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz1e.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=(node+n2w 48)%w)in *;set(child:=theWord(memory u slot))in *.
apply(indexed_interior_loop_closed start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qzae0.

Module Qzae1.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Import Qz957 Qz282 Qz968 Qz5f3.
Import Qz9f8 Qza21 Qz5d5.
Import Qz9e4 Qz9e7 Qz9f7 Qz9f5 Qz9b1 Qz955.
Import Qza1e Qza7a Qz9da Qz9b5 Qz9b3 Qz3ab.
Import Qzae0 Qzadc Qza8d Qzade Qzadd Qza89 Qza03 Qz9b9.
Theorem internal_updates_closed {F}(start:state 64 F) h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
timed_internal_updates start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:internal_insertions start h hdr lower).
{ apply(internal_insertions_from_loop start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz [Kind|Kind] Buf Args T Loop Bound.
- exact(indexed_extension_root_closed start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(indexed_branch_root_loop start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(indexed_interior_loop_closed start h hdr lower M B Low) Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _) Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(saved_delete_setter start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem initialized_index_loop_closed input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->w2n hdr<=w2n h ->
reached Qz1e.entry_call start index_loop head ->table_and_tree head hdr h ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->table_and_tree t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(timed_index_loop input ctxt s0 k head t hdr h lower D Prior Saved(internal_updates_closed start h hdr lower M(declaration_base _ _ _ D)Low Prior Saved) Low Hit Inv E Time).
Qed.
End Qzae1.

Module Qzae2.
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
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz8f Qz4f6.
Theorem indexed_builder_restores_heap {F}(s t:state 64 F)mark ret:
code s=guest_table ->heap_ptr_at s mark ->evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t mark.
Proof.
intros C Hp E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & _ & Look & Run & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s))z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(av & body & ps & sh & h & fin & end_ & _ & _ & New & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & _ & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
assert(Mk:has_word head(strlit "mark")mark)by(unfold head,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:has_word post(strlit "mark")mark)by(unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mk).
destruct(returning_sequence (Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ post final ret eq_refl Phase)as(after & Root & Rest).
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ after final ret eq_refl Rest)as(released & Release & End).
assert(Ma:has_word after(strlit "mark")mark)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Root);exact Mp).
assert(Ca:code after=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(release_mark_effect after released mark Ca Ma Release)as(_ & _ & Gr).
destruct(encoding_return released final (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(heap_ptr_at released mark);unfold heap_ptr_at;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma indexed_call_heap_floor {F}(s t:state 64 F)args low:
code s=guest_table ->allocated_through low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->allocated_through low(globals t).
Proof.
intros C (mark & Hp & B) E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & _ & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(indexed_builder_restores_heap (set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End Qzae2.

Module Qzae3.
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
Theorem timed_returning_indexed_builder_table input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros D start At Prior Saved Fill (mark & Hp & Low & Fit) Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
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
destruct(reached_indexed_empty_layout start u M B Init)as(h & Key & Owned).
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
assert(Head:reached Qz1e.entry_call start index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached Qz1e.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(initialized_index_loop_closed input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(timed_root_tail_via_fills start post final mark hdr dst mark ret lower M B Low (Fill mark Low) Post Graph Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End Qzae3.

Module Qzae4.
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

Import Qz8f6 Qz170.
Import Qz908 Qz8f9 Qze0 Qz957 Qz8fe Qz362 Qz2ac.
Definition tx_root_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition tx_root_body:=match prefix_target tx_root_binding [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]tx_root_body.
Definition at_tx_trie(p:prog 64):=match p with Seq(panLang.Call _ f [_;_;Var Local k]) _=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target tx_root_binding [] byte_tail=Some tx_root_allocation /\
prefix_target at_tx_trie [strlit "txr"] tx_root_body=Some indexed_transactions /\
forallb(excluded_entry tx_root_binding writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_transaction_digest_buffer {F}(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(strlit "txr")dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ tx_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "txr") tx_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzae4.

Module Qzae5.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_spine b
|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f &&checked_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma spine_caller_path {F} p:checked_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;
first[pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem spine_site_unique {F} p (s u v:state 64 F) goal:checked_spine p=true ->code s=guest_table ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply caller_mark_unique;[exact(spine_caller_path p Q s u goal C A Mark)|exact(spine_caller_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Qzae5.

Module Qzae6.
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
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qzae4 Qzae5.
Definition header_trie_leaf f:=negb(bool_decide(f=strlit "payload_header" \/ f=strlit "run_attempt" \/ f=strlit "verify_stateless_new_payload" \/ f=strlit "main" \/ f=strlit "attempt_l1" \/ f=strlit "attempt_l2" \/ f=strlit "attempt_l3" \/ f=strlit "attempt_l4" \/ f=strlit "attempt_l5" \/ f=strlit "attempt_l6" \/ f=strlit "attempt_l7")).
Example header_trie_single_site:
forallb(excluded_entry at_tx_trie header_trie_leaf)(functions guestAst)=true /\
checked_spine at_tx_trie header_trie_leaf payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transaction_digest_at_reached_call {F}(s t pre:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run At.
destruct(header_transaction_digest_buffer s t hdr ret M H Cap Run)as(p & last & dst & Site & _ & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site) (proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qzae6.

Module Qzae7.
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
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qz9d7 Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qz4f Qz67.
Definition withdrawal_array_bytes:exp 64:=Op asm.Add [Panop Mul [Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition allocate_withdrawal_array:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[withdrawal_array_bytes].
Theorem withdrawal_array_allocated {F}(s t:state 64 F)hp n:
code s=guest_table ->heap_ptr_at s hp ->has_word s(strlit "nwd")n ->evaluate(allocate_withdrawal_array,s)=(None,t) ->
let bytes:=((n*n2w 16)+n2w 16)%w in let next:=heap_next hp bytes in
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\
locals t=locals s /\memory t=memory s /\w2n next<=w2n heap_limit /\(w2n hp<=w2n heap_limit ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s withdrawal_array_bytes=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold withdrawal_array_bytes;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold allocate_withdrawal_array in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|] z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Bytes:has_word entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B)as(base & At & Room & Lim & -> & Mem & G).
change(heap_ptr_at s base)in At;unfold heap_ptr_at in Hp,At;rewrite Hp in At;injection At as <-.
split;[change((globals z |+ (strlit "wd_rlp_slices",ValWord hp))=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End Qzae7.

Module Qzae8.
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
Definition withdrawal_loop_phase:=match after_header_trie with Dec _ _ _ (Seq _ (Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition withdrawals_loop:=match withdrawal_loop_phase with Seq p _=>p|_=>panLang.Skip end.
Definition withdrawal_builder_tail:=match withdrawal_loop_phase with Seq _ q=>q|_=>panLang.Skip end.
Theorem reached_withdrawal_array_frame {F}(s t:state 64 F)hdr dst ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")dst ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached after_header_trie s withdrawal_loop_phase head /\evaluate(withdrawal_loop_phase,head)=(Some(panSem.Return ret),last) /\
eval s(header_load(strlit "pl")56)=Some(ValWord n) /\has_word head(strlit "i")(n2w 0) /\has_word head(strlit "nwd")n /\has_word head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\heap_ptr_at head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n heap_limit /\
memory head=memory s /\(sponge_block_table s hdr ->sponge_block_table head hdr).
Proof.
intros M (base & Hp & Low & Cap) Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & z & Read & _ & Site & Body & ->).
destruct(scalar_load_word _ _ _ Read)as(n & ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in *.
destruct(returning_sequence allocate_withdrawal_array _ en z ret eq_refl Body)as(u & Alloc & Tail).
assert(N:has_word en(strlit "nwd")n)by reflexivity.
destruct(withdrawal_array_allocated en u base n (proj1 M) Hp N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(next:=heap_next base((n*n2w 16)+n2w 16)%w)in *.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached after_header_trie s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i & last & [= <-] & _ & Hit & Run & ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
exists n,base,next,head,last;refine (conj Hit (conj Run (conj Read (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj Low (conj (Room Cap) (conj Limit _))))))))))).
- unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at u next);unfold heap_ptr_at;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(sponge_block_table_frame s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.

Theorem reached_withdrawal_array {F}(s t:state 64 F)hdr dst ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")dst ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached after_header_trie s withdrawal_loop_phase head /\evaluate(withdrawal_loop_phase,head)=(Some(panSem.Return ret),last) /\
eval s(header_load(strlit "pl")56)=Some(ValWord n) /\has_word head(strlit "i")(n2w 0) /\has_word head(strlit "nwd")n /\has_word head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\heap_ptr_at head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n heap_limit /\
(sponge_block_table s hdr ->sponge_block_table head hdr).
Proof.
intros M Floor D E;destruct(reached_withdrawal_array_frame s t hdr dst ret M Floor D E)
as(n & base & next & head & last & Hit & Run & Read & I0 & Count & W & Slots & Hp & Lo & Size & Cap & _ & Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End Qzae8.

Module Qzae9.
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
Lemma empty_indexed_call_table {F}(s t:state 64 F)array count out dst hdr:
mapped s ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M (mark & Hp & Low & Fit) Tab N O Dlow Dfit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Nz:has_word en(strlit "n")(n2w 0))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:has_word en(strlit "out")dst)by reflexivity.
destruct(empty_index_builder_frame en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_ & Globals & Older).
apply(sponge_block_table_frame en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End Qzae9.

Module Qzaea.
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
Definition withdrawal_row:=match withdrawals_loop with While _ row=>row|_=>panLang.Skip end.
Definition after_withdrawal_trie:=match withdrawal_builder_tail with Seq _ p=>p|_=>panLang.Skip end.
End Qzaea.

Module Qzaeb.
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
Import Qzaea Qz51 Qz50 Qz1c.
Definition publish_withdrawal := match withdrawal_row with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem publish_withdrawal_descriptor {F}(s t:state 64 F) base i buf size:
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
has_word s(strlit "i")i -> FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->
evaluate(publish_withdrawal,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in
locals t=locals s |+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s /\
memory t slot=Word buf /\ memory t(slot+n2w 8)%w=Word size /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(seq_done _ _ _ _ Run) as(u & A & Rest).
destruct(seq_done _ _ _ _ Rest) as(v & B & Adv).
destruct(store_keeps_bindings _ _ _ _ A) as(Lu & Gu).
destruct(store_keeps_bindings _ _ _ _ B) as(Lv & Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_ =>
assert(D:eval s de=Some(ValWord slot)) by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);
assert(V:eval s val=Some(ValWord buf)) by(cbn[eval];rewrite Pair;reflexivity) end.
destruct(stored_word _ _ _ _ _ _ D V A) as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w)) by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);
assert(V':eval u val=Some(ValWord size)) by(cbn[eval];rewrite Lu,Pair;reflexivity) end.
destruct(stored_word _ _ _ _ _ _ D' V' B) as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w)) in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(assignment_state _ _ _ _ Adv) as(val & Inc & ->).
cbn [eval OPT_MMAP] in Inc;rewrite Lv,Lu,I in Inc;injection Inc as <-.
split;[cbn [set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End Qzaeb.

Module Qzaec.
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
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f3 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Local Opaque header_width.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import alignment.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb Qz389.
Import Qz3fd.
Import Qz409 Qz3a7 Qz394 Qz2ef Qz3ef Qz82.
Theorem measure_list_continuation {F} (s t:state 64 F) payload tail ret:
mapped s ->has_word s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\ globals t=globals fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(header_width payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End Qzaec.

Module Qzaed.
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
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Definition finish_list_tail :=
match function_body guestFn_rlp_finish_list with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem finish_list_tail_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "hl")(n2w 1) ->
has_word s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence copy _ _ _ _ eq_refl E) as(u & Copy & R).
destruct(returning_sequence header _ _ _ _ eq_refl R) as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w)) by
(unfold finish_copy_dst;cbn [eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1) by (apply frame_slot_offset;lia).
destruct(Qz156.copy_call_range s u finish_copy_dst finish_copy_source (loc "payload") _ n (proj1 M) A P
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as(Lu & W).
assert(Gu:globals u=globals s) by(exact(globals_check_sound _ copy_globals_env copy eq_refl s u _ (proj1 M) Copy)).
pose proof(mapped_preserved _ _ _ _ Copy M) as Mu.
destruct(ordinary_call_exit _ _ _ _ _ Header Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(returning_list_header entry z dst val (proj1 Mu) eq_refl ltac:(lia) Call) as(k & K & _ & Gz & Z) end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn [eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by (cbn [set_locals dec_clock] in *;lia);apply W;lia]].
Qed.
End Qzaed.

Module Qzaee.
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
Import Qzaec Qzaed Qz4d Qz3ef.
Theorem finish_short_list_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_end")(dst+n2w(9+n))%w ->
n<=48 ->w2n dst+64<dimword 64 ->evaluate(function_body guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & V & E & ->).
cbn [eval OPT_MMAP] in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v) in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s) in E.
assert(Pay:has_word st(strlit "payload")(n2w n)) by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(measure_list_continuation st z (n2w n) finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(W:header_width(n2w n)=1).
{ unfold header_width;cbn [asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64)) with 55;rewrite w2n_n2w,N.mod_small by (change(dimword 64) with 18446744073709551616;lia).
destruct(55 <? n) eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:has_word entry(strlit "dst")dst) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:has_word entry(strlit "hl")(n2w 1)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:has_word entry(strlit "payload")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(finish_list_tail_range entry fin dst n ret Me Ds H Pn Bound Fit Tail) as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qzaee.

Module Qzaef.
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

Definition withdrawal_index_bind :=
match function_body guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _ (Dec _ _ _ rest) => rest | _ => Skip end.
Definition withdrawal_index_value :=
match withdrawal_index_bind with
| DecCall _ _ _ [_;v] _ => v | _ => Const(n2w 0) end.

Theorem withdrawal_payload_range {F} (s t:state 64 F) buf ret:
mapped s -> has_word s(strlit "buf")buf ->
has_word s(strlit "p")(buf+n2w 9)%w -> w2n buf+180<dimword 64 ->
evaluate(withdrawal_index_bind,s)=(Some(panSem.Return ret),t) ->
exists u fin n, evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ has_word u(strlit "buf")buf /\ 24<=n<=48 /\
has_word u(strlit "p")(buf+n2w(9+n))%w /\ globals u=globals s /\
unchanged_around_bytes s u (w2n buf+9) n /\ memory t=memory fin /\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w) in *.
assert(Pos:w2n p=w2n buf+9) by (unfold p;apply frame_slot_offset;lia).
change(evaluate(DecCall(strlit "w") One(strlit "rlp_encode_word")[loc "p";withdrawal_index_value]
(Seq cursor_advance withdrawal_after_index),s)=(Some(panSem.Return ret),t)) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s withdrawal_index_value) as [v|] eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(word_arg_value withdrawal_index_value s v eq_refl V) as(w & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(rlp_word_output_range entry z p w val (proj1 M) eq_refl eq_refl ltac:(lia) Call) as(k & K & -> & G & Mem) end.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Tail) as(next & Adv & Rest).
destruct(advance_by_width _ _ _ _ _ P Adv) as(Pn & Gn & Mn).
assert(Mnxt:mapped next) by (eapply mapped_preserved;[exact Adv|exact(mapped_preserved _ _ _ _ Call M)]).
assert(Bn:has_word next(strlit "buf")buf).
{ destruct(assignment_state _ _ _ _ Adv) as(v & A & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
destruct(withdrawal_reaches_finish next fin _ ret Mnxt Pn ltac:(lia) Rest)
as(u & j & Finish & Mu & Bu & J & Pu & Gu & Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold has_word in *;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite <- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s) in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End Qzaef.

Module Qzaf0.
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
Import Qz5 Qz18 Qz67 Qz4f Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma exact_allocate_binding {F}(s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body (conj eq_refl (conj eq_refl Gl))))).
Qed.
End Qzaf0.

Module Qzaf1.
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
Import Qzaef Qz959 Qzaf0 Qz4d Qz4f Qz2ef Qz159.
Definition withdrawal_buffer_body :=
match function_body guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem allocated_withdrawal_payload {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ has_word u(strlit "buf")hp /\ 24<=n<=48 /\ has_word u(strlit "p")(hp+n2w(9+n))%w /\
heap_ptr_at u(heap_next hp(n2w 64)) /\ w2n hp+64<=w2n(heap_next hp(n2w 64)) /\
w2n(heap_next hp(n2w 64))<=w2n heap_limit /\ unchanged_around_bytes s u (w2n hp+9)n /\ memory t=memory fin /\globals t=globals fin /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(exact_allocate_binding s t (strlit "buf") (Const(n2w 64)) withdrawal_buffer_body 64 hp ret M Hp Bound
ltac:(vm_compute;reflexivity) eq_refl E) as (b & out & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb).
assert(Buf:has_word b(strlit "buf")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])withdrawal_index_bind,b)=(Some(panSem.Return ret),out)) in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (v & z & V & Run & ->).
cbn [eval OPT_MMAP] in V;rewrite Buf in V;injection V as <-.
set(entry:=set_var _ _ b) in Run.
assert(Be:has_word entry(strlit "buf")hp) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:has_word entry(strlit "p")(hp+n2w 9)%w) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(withdrawal_payload_range entry z hp ret Mb Be Pe ltac:(change(w2n heap_limit) with 2952790016 in Bound;change(dimword 64) with 18446744073709551616;lia) Run)
as(u & fin & n & End & Mu & Bu & Nn & Pu & Gu & Frame & Last & Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold heap_ptr_at;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
Qed.
End Qzaf1.

Module Qzaf2.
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
Import Qzaee Qzaf1 Qz959 Qz4f Qz159.
Theorem returning_withdrawal_encoding {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists size,25<=size<=49 /\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\
w2n hp+64<=w2n(heap_next hp(n2w 64)) /\w2n(heap_next hp(n2w 64))<=w2n heap_limit /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))) /\ unchanged_around_bytes s t (w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(allocated_withdrawal_payload s t hp ret M Hp Fit Run)
as(u & fin & n & End & Mu & Buf & Nn & P & Hu & Room & Limit & Frame & Mem & Gt & Gu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ End)
as(vs & pc & ls & sh & value & z & last & Args & Look & Compact & Ret & ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Buf,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_ =>
destruct(finish_short_list_range entry z hp n value Mu eq_refl eq_refl ltac:(lia)
ltac:(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia) Compact) as(-> & G & Out) end.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval OPT_MMAP set_var set_locals locals] in Ret;
rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as <- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
Qed.
End Qzaf2.

Module Qzaf3.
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
Import Qzaea Qzaeb Qzaf2 Qz159 Qz4f Qz173 Qz40 Qz42.
Theorem withdrawal_row_effect {F}(s t:state 64 F) hp base i:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->has_word s(strlit "i")i ->
evaluate(withdrawal_row,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in let next:=heap_next hp(n2w 64) in
exists size,25<=size<=49 /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n heap_limit /\has_word t(strlit "i")(i+n2w 1)%w /\
memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(n2w size) /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(function_body guestFn_encode_withdrawal_rlp,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_ =>
destruct(returning_withdrawal_encoding en z hp val M H Cap Call) as(size & B & -> & Room & Limit & G & W) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base)) by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:has_word entry(strlit "i")i) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(publish_withdrawal_descriptor entry u base i hp (n2w size) Gr Ir eq_refl Body) as(Lu & Gu & Wa & Wb & Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply leave_word;[discriminate|unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
Qed.
End Qzaf3.

Module Qzaf4.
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
Import Qzaea Qzaeb Qzaf2 Qz159 Qz4f Qz173 Qz40 Qz42.

Import Qzaf3.
Definition withdrawal_slot(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition withdrawal_prefix {F}(s:state 64 F)(base:word 64)(n filled top:N):=
forall k,k<filled ->exists buf size,
w2n base+n*16<=w2n buf /\ w2n buf+64<=top /\ 25<=size<=49 /\
memory s(withdrawal_slot base k)=Word buf /\memory s(withdrawal_slot base k+n2w 8)%w=Word(n2w size).

Lemma withdrawal_slot_position(base:word 64) n k:
k<n ->w2n base+n*16<dimword 64 ->
w2n(withdrawal_slot base k)=w2n base+k*16 /\w2n(withdrawal_slot base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(withdrawal_slot base k)=w2n base+k*16) by(apply frame_slot_offset;lia).
split;[exact P|rewrite frame_slot_offset by lia;lia].
Qed.

Theorem withdrawal_prefix_step {F}(s t:state 64 F) hp base j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->has_word s(strlit "i")(n2w j) ->j<n ->
withdrawal_prefix s base n j (w2n hp) ->evaluate(withdrawal_row,s)=(None,t) ->
let next:=heap_next hp(n2w 64) in
withdrawal_prefix t base n (j+1)(w2n next) /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n heap_limit /\has_word t(strlit "i")(n2w(j+1)) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(withdrawal_row_effect s t hp base (n2w j) M H Cap Ar I Run)
as(size & B & G & Grow & Limit & It & Wa & Wb & Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(withdrawal_slot base j) in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64) by(change(w2n heap_limit) with 2952790016 in Cap;change(dimword 64) with 18446744073709551616;lia).
destruct(withdrawal_slot_position base n j Lt Fit) as(P & Q).
split.
- intros k K;destruct(N.eq_dec k j) as[->|Diff].
+ exists hp,size;auto.
+ assert(Kj:k<j) by lia;destruct(Prior k Kj) as(buf & len & Lo & Hi & Width & A & D).
destruct(withdrawal_slot_position base n k ltac:(lia) Fit) as(X & Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qzaf4.

Module Qzaf5.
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
Import Qz960 Qz95f Qz95d Qz95e Qzaf4 Qz4f Qz159.
Definition request_prefix {F}(s:state 64 F)(base:word 64)(filled top:N):=
forall k,k<filled ->exists buf size,w2n base+80<=w2n buf /\ 1<=w2n size /\w2n buf+w2n size<=top /\
memory s(withdrawal_slot base k)=Word buf /\memory s(withdrawal_slot base k+n2w 8)%w=Word size.
Theorem request_row_prefix {F}(s t:state 64 F)base hp n:
mapped s ->has_word s(strlit "arr")base ->has_word s(strlit "n")(n2w n) ->n<5 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+80<=w2n hp ->request_prefix s base n(w2n hp) ->
evaluate(request_array_row,s)=(None,t) ->
exists next count,n<=count<=n+1 /\has_word t(strlit "n")(n2w count) /\request_prefix t base count(w2n next) /\
heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(request_row_choice s t base (n2w n) M Arr Nn Run)as(b & v & Mb & Mem & G & Ab & Nb & If & Mt & Gt & Transfer).
destruct(if_or_skip _ _ _ _ If)as[(w & _ & _ & Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold request_prefix;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold heap_ptr_at;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite G;exact H).
destruct(active_request_blob b v hp base (n2w n) Mb Hb Cap Ab Nb Blob)as(len & next & Size & Limit & Gv & Nv & Wa & Wb & Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(withdrawal_slot base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(withdrawal_slot_position base 5 n Count Fit)as(P & Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+ exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+ destruct(Prefix k ltac:(lia))as(ptr & sz & Lo & One & End & A & D).
destruct(withdrawal_slot_position base 5 k ltac:(lia) Fit)as(X & Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold heap_ptr_at;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+ intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence || reflexivity.
+ intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qzaf5.

Module Qzaf6.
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
Import Qz380 Qz378 Qz414 Qz7eb Qz86 Qz56.
Definition sha_state_words:list N:=[0;8;16;24;32;40;48;56].
Definition sha_state_code (block:bool):=function_body(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:writes_local_slots(strlit "stp")sha_state_words(sha_state_code block)=true /\
Qz86.globals_check no_reads(sha_state_code block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(function_body guestFn_st_be32)=true /\
Qz86.globals_check no_reads(function_body guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma sha_state_frame {F} block(s t:state 64 F)ptr ret:
code s=guest_table ->has_word s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->
evaluate(sha_state_code block,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W & G).
split;[exact(Qz86.globals_check_sound no_reads (fun f (H:no_reads f=true)=>False_rect _ ltac:(discriminate)) _ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i sha_state_words ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold sha_state_words in Inside;cbn in Inside;intuition lia).
subst a;rewrite frame_slot_offset in Sep by lia;lia. }
exact(proj2(local_slots_sound _ _ _ W s t _ ptr a P Avoid (or_intror(ex_intro _ _ eq_refl)) E)).
Qed.


Lemma sha_be32_frame {F}(s t:state 64 F)ptr r:
code s=guest_table ->has_word s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->
evaluate(function_body guestFn_st_be32,s)=(r,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W & G);split.
- exact(Qz86.globals_check_sound no_reads (fun f (H:no_reads f=true)=>False_rect _ ltac:(discriminate)) _ G s t r C E).
- intros a Sep;exact(proj1(byte_output_sound _ _ _ W s t ptr r a P Fit Sep E)).
Qed.
End Qzaf6.

Module Qzaf7.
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
Import Qzaf6 Qz83 Qz2f Qz7 Qz8f Qz1c Qz5f3.
Definition sha_blocks_guard:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition sha_blocks:=While sha_blocks_guard sha_step.

Lemma sha_compress_call {F}(s t:state 64 F)src ptr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(function_body guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_state_frame true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma sha_guard_value {F}(s:state 64 F)n i:
has_word s(strlit "len")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s sha_blocks_guard=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold sha_blocks_guard;cbn[eval loc];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem sha_completed_blocks {F}(s t:state 64 F)ptr n i:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
has_word s(strlit "len")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(sha_blocks,s)=(None,t) ->
exists j,has_word t(strlit "i")(n2w j) /\j<=n /\n-j<64 /\globals t=globals s /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C P Fit N I Le Bound E;unfold sha_blocks in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(sha_guard_value s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(sha_step,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(byte_flow_sound sha_step eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(seq_done _ _ _ _ Row)as(v & Call & Inc).
destruct(sha_compress_call (dec_clock s) v hash_ptr ptr C P Fit Call)as(G & W).
pose proof(discard_call_locals _ _ _ _ Call)as L.
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Inc)as(x & Add & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence || reflexivity).
assert(Iz:has_word next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH (n-(i+64))ltac:(lia) next (i+64) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Row) C) Pz Fit
ltac:(unfold has_word;rewrite Names by discriminate;exact N) Iz More Bound E)as(j & J & B & R & Gt & Keys & Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
Qed.
End Qzaf7.

Module Qzaf8.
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
Import Qzaf6 Qz7 Qz8f Qz51 Qz41 Qz1c Qz5f3 Qz4d.
Definition sha_finish_loop:=match function_body guestFn_sha256_finish with Dec _ _ _ (Seq p _)=>p|_=>Skip end.
Definition sha_finish_row:=match sha_finish_loop with While _ p=>p|_=>Skip end.

Lemma be32_discard {F}(s t:state 64 F) dest value ptr:
code s=guest_table ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->
evaluate(discard "st_be32"[dest;value],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs) in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(sha_be32_frame en z ptr _ C eq_refl Fit B)end.
Qed.

Lemma sha_finish_rows {F}(s t:state 64 F) out j:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->
evaluate(sha_finish_loop,s)=(None,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g sha_finish_row,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as <-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(sha_finish_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound sha_finish_row eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(seq_done _ _ _ _ Step)as(u & Call & Inc).
pose proof(indexed_eval (dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold indexed_word in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply frame_slot_offset;lia).
lazymatch type of Call with evaluate(panLang.Call _ _ [?de;?val],_)=_=>destruct(be32_discard (dec_clock s) u de val (out+n2w(j*4))%w C D ltac:(lia) Call)as(L & Gu & Frame)end.
destruct(assignment_state _ _ _ _ Inc)as(v & Add & ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as <-.
set(next:=set_var _ _ u)in *.
assert(Iz:has_word next(strlit "i")(n2w(j+1)))by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:has_word next(strlit "out")out)by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia) next eq_refl (j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C) Oz Iz ltac:(lia) Fit Run)as(Gt & W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem sha_finish_frame {F}(s t:state 64 F)out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & [= <-] & Run & ->).
set(head:=set_var _ _ s)in Run.
destruct(Qz8f.seq_return_after sha_finish_loop _ head fin ret (fun x y v X=>byte_flow_sound sha_finish_loop eq_refl x y _ X) Run)as(u & Loop & End).
assert(O:has_word head(strlit "out")out)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(encoding_return u fin (Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(sha_finish_rows head u out 0 C O eq_refl ltac:(lia) Fit Loop).
Qed.
End Qzaf8.

Module Qzaf9.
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
Import Qzaf6 Qzaf8 Qzaf7 Qz17d Qz1a8 Qz7 Qz1c Qz8f.
Definition sha_global k:exp 64:=Var Global(strlit k).
Definition sha_length_address:exp 64:=Op asm.Sub[Op asm.Add[sha_global "sha_pad";loc "total"];Const(n2w 8)].
Definition sha_length_value:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition sha_compress src:=discard "sha256_block"[sha_global "sha_st";src].
Definition sha_second_block:=If(Cmp asm.Equal(loc "total")(Const(n2w 128)))
(sha_compress(Op asm.Add[sha_global "sha_pad";Const(n2w 64)]))Skip.
Definition sha_finish_call:=discard "sha256_finish"[sha_global "sha_st";loc "out"].
Definition sha_final_blocks:=Seq(discard "st_be64"[sha_length_address;sha_length_value])
(Seq(sha_compress(sha_global "sha_pad"))(Seq sha_second_block(Seq sha_finish_call(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes (a p:word 64)n:=w2n a+8<=w2n p \/ w2n p+n<=w2n a.
Definition sha_outside a st pad out:=outside_bytes a st 64 /\outside_bytes a pad 128 /\outside_bytes a out 32.
Definition sha_globals {F}(s:state 64 F)(st pad:word 64):=
FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma sha_finish_discard {F}(s t:state 64 F)out:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(sha_finish_call,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[sha_global "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc sha_global]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(function_body guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_finish_frame en z out val C eq_refl Fit B)end.
Qed.

Lemma sha_final_blocks_frame {F}(s t:state 64 F)st pad out total ret:
code s=guest_table ->sha_globals s st pad ->has_word s(strlit "total")(n2w total) ->has_word s(strlit "out")out ->
(total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(sha_final_blocks,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros C (St & Pad) Tot O Size StFit PadFit OutFit Run.
assert(D:eval s sha_length_address=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold sha_length_address;cbn[eval OPT_MMAP loc sha_global];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply frame_slot_offset;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(call_store_range _ _ _ _ _ _ _ ret _ (w2n pad) 128 store64_lookup C D
(fun en last rv Ce Arg E=>st_be64_writes en last _ rv (w2n pad)128 Ce Arg ltac:(lia) ltac:(lia) ltac:(lia) E) Run)
as(u & Lu & Cu & (Gu & Wu) & Rest).
destruct(returning_sequence (sha_compress(sha_global "sha_pad")) _ u t ret eq_refl Rest)as(v & First & More).
destruct(sha_compress_call u v _ st Cu ltac:(rewrite Gu;exact St) StFit First)as(Gv & Wv).
destruct(returning_sequence sha_second_block _ v t ret eq_refl More)as(z & Second & Tail).
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v /\globals z=globals v /\unchanged_around_bytes v z(w2n st)64).
{ destruct(if_or_skip _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[split;[exact(discard_call_locals _ _ _ _ Call)|exact(sha_compress_call _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz & Gz & Wz).
destruct(returning_sequence sha_finish_call _ z t ret eq_refl Tail)as(q & Finish & End).
assert(Oz:has_word z(strlit "out")out)by(unfold has_word;rewrite Lz,(discard_call_locals _ _ _ _ First),Lu;exact O).
destruct(sha_finish_discard z q out (eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv) Oz OutFit Finish)as(Gq & Wq).
destruct(encoding_return q t (Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a (A & B & Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption || reflexivity].
Qed.
End Qzaf9.

Module Qzafa.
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
Import Qzaf9 Qz7 Qz414 Qz16a Qz86 Qz3bc Qz362 Qz1c Qz4d.
Definition sha_pad_global:=sha_global "sha_pad".
Definition sha_total_test:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))
(Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition sha_tag_address:exp 64:=Op asm.Add[sha_pad_global;loc "rem"].
Definition sha_pad_body:=Seq(discard "memzero"[sha_pad_global;Const(n2w 128)])
(Seq(discard "memcpy"[sha_pad_global;Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte sha_tag_address(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq sha_total_test sha_final_blocks)))).

Theorem sha_pad_frame {F}(s t:state 64 F)st pad out n ret:
mapped s ->sha_globals s st pad ->has_word s(strlit "rem")(n2w n) ->n<64 ->has_word s(strlit "out")out ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(sha_pad_body,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros M (St & Pad) Rem Small O StFit PadFit OutFit E.
destruct(returning_sequence (discard "memzero" _) _ s t ret eq_refl E)as(u & Zero & R).
destruct(dynamic_clear_range s u sha_pad_global (Const(n2w 128)) pad 128 (proj1 M) Pad eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[sha_pad_global;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(returning_sequence copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u sha_pad_global=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(Qz414.copy_call_range u v sha_pad_global (Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qz86.globals_check_sound _ copy_globals_env copy eq_refl u v _ Cu Copy)).
pose proof(discard_call_locals _ _ _ _ Copy)as Lv.
destruct(after_byte_store _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v sha_tag_address=Some(ValWord(pad+n2w n)%w)).
{ unfold sha_tag_address;cbn[eval OPT_MMAP sha_pad_global sha_global loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply frame_slot_offset;lia).
destruct(byte_write_range sha_tag_address (Const(n2w 128)) v z _ (w2n pad)128 TagAddr ltac:(lia) Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(returning_sequence sha_total_test sha_final_blocks head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\has_word q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\has_word q(strlit "out")out).
{ destruct(if_or_skip _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(assignment_state _ _ _ _ A)as(x & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:sha_globals q st pad)by(unfold sha_globals;rewrite Gq,Gz,Gv,Gu;auto).
destruct(sha_final_blocks_frame q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf & Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_ & PadSep & _);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia || reflexivity.
Qed.
End Qzafa.

Module Qzafb.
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
Import Qzaf6 Qzaf7 Qzaf9 Qzafa Qz83 Qz7 Qz8f Qz4d Qz1c Qz5f3 Qz378 Qz414.
Definition sha_init_call:=discard "sha256_state_init"[sha_global "sha_st"].
Lemma sha_init_frame {F}(s t:state 64 F)ptr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(sha_init_call,s)=(None,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[sha_global "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval sha_global]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sha256_state_init")=Some([(strlit "stp",One)],(function_body guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_state_frame false en z ptr val C eq_refl Fit B)end.
Qed.

Theorem sha256_frame {F}(s t:state 64 F) st pad out n ret:
mapped s ->sha_globals s st pad ->has_word s(strlit "out")out ->has_word s(strlit "len")(n2w n) ->n+64<dimword 64 ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros M (St & Pad) O Len Small StFit PadFit OutFit E.
destruct(returning_sequence sha_init_call _ s t ret eq_refl E)as(u & Init & Rest).
destruct(sha_init_frame s u st (proj1 M) St StFit Init)as(Gu & Wu);pose proof(discard_call_locals _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qz8f.seq_return_after sha_blocks _ head fin ret (fun x y v X=>byte_flow_sound sha_blocks eq_refl x y _ X) Phase)as(z & Blocks & After).
assert(Mh:mapped head)by(exact(mapped_preserved _ _ _ _ Init M)).
assert(LenH:has_word head(strlit "len")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(sha_completed_blocks head z st n 0 (proj1 Mh) StH StFit LenH eq_refl ltac:(lia) Small Blocks)
as(j & Iz & Le & R & Gz & Keys & Wz).
assert(Nz:has_word z(strlit "len")(n2w n))by(unfold has_word;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:sha_globals b st pad)by(unfold sha_globals;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:has_word b(strlit "out")out)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(sha_pad_frame b last st pad out (n-j)ret (mapped_preserved _ _ _ _ Blocks Mh) Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf & Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End Qzafb.

Module Qzafc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.
Import Qzaf9 Qz44f Qz159.
Lemma sha_initial_globals {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(sha_start,s)=(None,t) ->
sha_globals t hp (heap_next hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "sha256_init")=Some([],(function_body guestFn_sha256_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e) in * end.
destruct(returning_sequence(allocate_global_bytes(strlit "sha_st")64) _ entry z rv eq_refl B) as (a & A & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "sha_pad")128) _ a z rv eq_refl E1) as (b & P & End).
destruct(allocate_global_layout entry a _ 64 hp C Hp Hi eq_refl A) as (_ & Hi1 & _ & G).
set(next:=heap_next hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 128 next (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Ha Hi1 eq_refl P) as (_ & _ & _ & G2).
destruct(encoding_return b z (panLang.Const(n2w 0))(n2w 0) rv eq_refl End) as (-> & ->).
unfold sha_globals;cbn [set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition after_sha_init(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition sha_runtime:=Seq sponge_start after_sponge_startup.
Example sha_runtime_checks:
List.forallb(entry_ok(strlit "sha_st")after_sha_init)(functions guestAst)=true /\
List.forallb(entry_ok(strlit "sha_pad")after_sha_init)(functions guestAst)=true /\
keeps_key(strlit "sha_st")after_sha_init sha_runtime=true /\keeps_key(strlit "sha_pad")after_sha_init sha_runtime=true.
Proof. vm_compute;auto. Qed.
Definition sha_state_address:word 64:=n2w sourceBase.
Definition sha_pad_address:=heap_next sha_state_address(n2w 64).
Example sha_buffers_before_sponge:w2n sha_state_address+64<=w2n sponge_frontier /\w2n sha_pad_address+128<=w2n sponge_frontier.
Proof. vm_compute;split;discriminate. Qed.
Theorem fixed_sha_runtime {F}(s a b:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->evaluate(sha_start,a)=(None,b) ->
forall p u,reached sha_runtime b p u ->sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Mem Sha p u Path;pose proof(mapped_preserved _ _ _ _ Mem M)as Ma;pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem)as Hp;rewrite Base in Hp.
destruct(sha_initial_globals a b sha_state_address (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha)as(St & Pad).
destruct sha_runtime_checks as(A & B & C & D).
unfold sha_globals;rewrite(proj2(reached_keeps_key _ _ A sha_runtime b p u (proj1 Mb) C Path)),(proj2(reached_keeps_key _ _ B sha_runtime b p u (proj1 Mb) D Path));auto.
Qed.
End Qzafc.

Module Qzafd.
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
Import Qzafb Qzaf9 Qzafc Qz44f Qz7 Qz8f.
Import Parameters.
Definition above_sha_before(floor:word 64)(a:word 64):=w2n sponge_frontier<=w2n a /\w2n a+8<=w2n floor.
Lemma sha_discard_outside {F}(s t:state 64 F)src len dest out floor:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,above_sha_before floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as <-.
destruct(Len v V)as(n & -> & Bound).
assert(Fn:FLOOKUP guest_table(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(sha256_frame en z sha_state_address sha_pad_address out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate) ltac:(vm_compute;reflexivity) Fit Run)as(G & Frame)end.
split;[exact G|intros a (Above & Before) Apart;apply Frame;unfold sha_outside,outside_bytes;destruct sha_buffers_before_sponge as(A & B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma sha_discard_older {F}(s t:state 64 F)src len dest out floor:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,above_sha_before floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(sha_discard_outside s t src len dest out floor M S Len D Fit E)as(G & W).
split;[exact G|intros a R;apply W;[exact R|left;unfold above_sha_before in R;lia]].
Qed.
End Qzafd.

Module Qzafe.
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
Definition request_hash_loop:=match function_body guestFn_compute_requests_hash with
|DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>Skip end.
Definition hash_descriptor_row:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition hash_slot_len:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem request_sha_row {F}(s t:state 64 F) base cat n j:
mapped s ->sha_globals s sha_state_address sha_pad_address ->has_word s(strlit "arr")base ->has_word s(strlit "cat")cat ->
has_word s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n heap_limit ->
request_prefix s base n(w2n cat) ->evaluate(hash_descriptor_row,s)=(None,t) ->
globals t=globals s /\(forall a,above_sha_before cat a ->memory t a=memory s a).
Proof.
intros M SG A C I (Lt & Small) Fit Prefix E.
destruct(seq_done _ _ _ _ E)as(u & Run & Inc).
destruct(Prefix j Lt)as(buf & len & Lo & Nonempty & Bound & _ & Ln).
assert(LAddr:eval s hash_slot_len=Some(ValWord(withdrawal_slot base j+n2w 8)%w)).
{ unfold hash_slot_len;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(withdrawal_slot base j+n2w 8)%w));unfold withdrawal_slot;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One hash_slot_len)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(scalar_load_word s _ v V)as(w & ->);pose proof(read_cell_word _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as <-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(indexed_eval s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold indexed_word in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _ [?src;?le;?de],_)=_ =>
destruct(sha_discard_older s u src le de (cat+n2w(j*32))%w cat M SG Len D ltac:(lia)
ltac:(change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run)as(G & W)end.
destruct(assignment_state _ _ _ _ Inc)as(v & V & ->);split;[exact G|exact W].
Qed.
End Qzafe.

Module Qzaff.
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
Import alignment.
Import Parameters SourceSemantics.
Import Qz378 Qz973 Qz411 Qz440 Qz3f7 Qz425.
Definition indexed_value_range(h ptr len:word64):=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n sponge_frontier<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition trie_value_offset(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition trie_value_cells kinds (live:word64->Prop) (a:word64):=exists n off,live n /\trie_value_offset(kinds n)=Some off /\
(a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition trie_value_assertion(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\indexed_value_range h (theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite (W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma leaf_input_from_value_graph {F}(s:state 64 F)h hp live kinds n:
mapped s ->trie_blocks(w2n hp)live kinds ->w2n h<=w2n hp ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(trie_value_assertion h kinds live)(memory s) ->live n ->kinds n=leaf_block ->leaf_input s hp n.
Proof.
intros M (Room & _) Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[trie_block_bytes]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\indexed_value_range h (theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(first_at_from_domain s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _ (proj2(proj2(First Pos))) Before)|exact Bound]]]]]]].
Qed.
End Qzaff.
