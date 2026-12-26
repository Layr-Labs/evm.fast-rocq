From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0025 ProofBatch0015 ProofBatch0005 ProofBatch0026 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0037 ProofBatch0008 ProofBatch0029 ProofBatch0044 ProofBatch0028 ProofBatch0007 ProofBatch0010 ProofBatch0016 ProofBatch0003 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0011 ProofBatch0001 ProofBatch0034 ProofBatch0032 ProofBatch0033 ProofBatch0035 ProofBatch0042 ProofBatch0043 ProofBatch0012 ProofBatch0013 ProofBatch0038 ProofBatch0041 ProofBatch0045 ProofBatch0036 ProofBatch0039 ProofBatch0047 ProofBatch0019 ProofBatch0046.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qza80.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34e.
Import Qz351 Qz8e.
Import Qz509.
Import Qz102 Qz3aa Qz8c1 Qz896 Qz8c6 Qz8ce Qz3a9 Qz8a.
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
End Qza80.

Module Qza81.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz89c Qz87a Qz87e.
Import Qz3aa.
Import Qz8ba.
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
unpaired_releases_from Qz15.entry_call s lower ->saved_pair_words Qz15.entry_call s lower ->
delete_concat_observer p=true ->reached Qz15.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena delete_concat_observer s u p lower delete_concat_excludes_writers delete_concat_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qza81.

Module Qza82.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz54c Qz854 Qz856 Qz545 Qz96.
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
End Qza82.

Module Qza83.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19d Qzb0 Qzd7 Qzaf Qz9b Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3ab Qz591 Qza82 Qz54c Qz545 Qz856 Qz854 Qz891.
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
End Qza83.

Module Qza84.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import byte alignment.
Import Qz924 Qz8ec Qza83 Qz3ab Qzd5 Qz891.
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
End Qza84.

Module Qza85.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz258 Qza84 Qza83 Qz3ab Qzd5 ProtectedGlobal.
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
End Qza85.

Module Qza86.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza81 Qza85.
Theorem installed_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start(function_body guestFn_nibbles_concat)s ->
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
End Qza86.

Module Qza87.
Import Qza3a.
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
Import Qz93e Qz909 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz908 Qz398 Qz907 Qz3af Qz3d4.
Import Qz93a Qza55.
Theorem framed_returning_leaf_constructor (track:bool) {F}(start s t:state 64 F) h hp live kinds hdr nib len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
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
End Qza87.

Module Qza88.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz907 Qza87 Qz3af.
Theorem tail_returning_leaf {F}(start s t:state 64 F) h hp live kinds hdr x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args p M B At Pool Buf Low Table X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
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
End Qza88.

Module Qza89.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3ab Qz3ae Qza88 Qz754 Qz335.
Definition after_concat:=match concat_finish with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma concat_child_length {F}(s:state 64 F) child len:has_word s(strlit "nc")child ->
memaddrs s(child+n2w 40)%w ->memory s(child+n2w 40)%w=panSem.Word len ->eval s child_len=Some(ValWord len).
Proof.
intros N Domain Cell;unfold child_len;cbn[eval];rewrite(increment_eval s _ _ _ N);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(child+n2w 40)%w))=Some(ValWord len));rewrite Cell;reflexivity|contradiction].
Qed.
Theorem leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_concat s ->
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
End Qza89.

Module Qza8a.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.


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
End Qza8a.

Module Qza8b.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza86 Qza89 Qz3ab Qz3ae Qz1c6 Qz335 Qza8a.
Theorem leaf_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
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
End Qza8b.

Module Qza8c.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz12c Qza8b Qz3ab Qz3ae Qz3ac Qz754 Qz1c6.
Lemma reached_skipped_guard {F}root(start s:state 64 F)g yes tail:
reached root start(Seq(If g yes panLang.Skip)tail)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start tail s.
Proof. intros At G;eapply reached_child;[exact At|apply seq_right_run;rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity]. Qed.
Theorem surviving_leaf_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(function_body guestFn__delete_ext_finish)s ->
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
End Qza8c.

Module Qza8d.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3d4 Qz3b3 Qzd2 Qz99.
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
End Qza8d.

Module Qza8e.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Import Qz3b5 Qz1dd.
Import Qzf5 Qzf3 Qz21f Qzf6 Qz77 Qz2ff Qz2f4 Qz2f1 Qz1e Qz6f Qz16 Qz2f3.
Import Parameters.
Import Qz3b6 Qz8b Qza8 Qz9d.
Import Qz736.
Import Qz749 Qz732.
Import Qz3c6 Qzcb.
Import extra.

Import Qz87f Qz3a9.
Import Qz880 Qz9a.
Import Qz8aa Qz891.
Import Qz8ab Qzb4.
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
End Qza8e.

Module Qza8f.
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
End Qza8f.

Module Qza90.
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
Import Qza8e Qza8f.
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
End Qza90.

Module Qza91.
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
Import Qza8e Qza90.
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
assert(Loc:Qz3aa.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz3aa.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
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
End Qza91.

Module Qza92.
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
Import Qza90 Qza91.
Theorem reached_saved_trie_push {F}(start s t:state 64 F)p h hp live kinds hdr sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(allocating_push(pending_is_extension p))s ->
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
assert(Loc:Qz3aa.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz3aa.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
destruct(framed_delete_push _ s t h hp live kinds hdr fp sp(saved_top fs)C Sp Fp ltac:(lia) ltac:(lia) Top Loc Pool T Low Run)as(P & T2 & Buf).
assert(Move:forall f,saved_frame_data s h hp live kinds f ->saved_frame_data t h hp live kinds f)by(intros f;destruct f;cbn[saved_frame_data];intuition).
exists q;split;[exact R|split;[exact(finished_push_active _ _ _ Run)|split;[exact G|split;[lia|split;[exact Room|split;[exact StackT|split;[exact P|split;[exact T2|split;[|exact Buf]]]]]]]]].
constructor;[apply Move;destruct p;exact New|eapply List.Forall_impl;[exact Move|exact Frames]].
Qed.
End Qza92.

Module Qza93.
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
Import Qza90 Qza91 Qza92 Qz8ac Qz44f Qza85.
Definition branch_descent_state {F}(t:state 64 F)h hp live kinds hdr node key len level fs j q child:=
let frames:=saved_branch q node(n2w j)::fs in
j<16 /\live_child live child /\has_word t(strlit "node")child /\has_word t(strlit "level")(level+n2w 1)%w /\
has_word t(strlit "go")(n2w 1) /\has_word t top_key q /\has_word t(strlit "key")key /\has_word t(strlit "klen")len /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\saved_stack_at t(w2n q)frames /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\List.Forall(saved_frame_data t h hp live kinds)frames /\split_buffer t h hp live kinds key len.
Theorem indexed_branch_descent {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start delete_index_binding s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qza93.

Module Qza94.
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

Import Qza6a Qza69 Qz942 Qza42.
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
End Qza94.

Module Qza95.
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
Import Qz1c Qz12c Qz44f Qzc.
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
End Qza95.

Module Qza96.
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
Import Qza95 Qz3af Qz386 Qzd2.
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
End Qza96.

Module Qza97.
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
Import Qz3b0.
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
End Qza97.

Module Qza98.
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
Import alignment.
Import Qza84 Qzd5 Qz854 Qz856.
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
End Qza98.

Module Qza99.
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
Import alignment.
Import Qz258 Qza98 Qza84 Qzd5 Qzd7 Qz9b Qzfe Qzaf.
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
End Qza99.

Module Qza9a.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz89c Qz87a Qz87e.
Import Qz3aa.
Import Qz8ba.
Import Qz3af.
Definition collapse_nibble_observer(p:prog 64):bool:=match p with
|DecCall k _ f _ (Seq (StoreByte _ _) _) => bool_decide(k=strlit "nib") && bool_decide(f=strlit "alloc")
|_=>false end.


Example collapse_nibble_excludes_writers:forallb(excluded_entry collapse_nibble_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example collapse_nibble_excludes_initializers:forallb(excluded_entry collapse_nibble_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem collapse_nibble_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call s lower ->saved_pair_words Qz15.entry_call s lower ->
reached Qz15.entry_call s collapse_alloc u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena collapse_nibble_observer s u collapse_alloc lower collapse_nibble_excludes_writers collapse_nibble_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qza9a.

Module Qza9b.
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
Import Qza97 Qz3af Qza99 Qzd5 Qzd7 Qza9a.
Definition collapse_node_choice:=match collapse_alloc with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Theorem installed_collapse_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz15.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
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
End Qza9b.

Module Qza9c.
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
Import Qz93e Qz909 Qz2c0.
Import Qz940 Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz908 Qz398 Qz907 Qz3af Qz3d4.
Import Qz93a Qza55.
Import Qz93f.
Theorem returning_extension_constructor {F}(start s t:state 64 F) h hp live kinds hdr nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args call M B At Pool Buf Low Table Valid X Y Z E.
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
destruct(returning_extension_constructor start entry u h hp live kinds hdr nib len child ret M B Site Pool Buf Low Table N Len Ch Valid Run)as(R & P & T & Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End Qza9c.

Module Qza9d.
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
Import Qz3b1 Qza9c Qza9b Qz3af.
Theorem collapse_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a)) \/
(kinds child<>branch_block /\reached Qz15.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz15.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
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
End Qza9d.

Module Qza9e.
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
Import Qz907 Qz3b1 Qz3af Qz335 Qza88 Qza9c.
Definition collapse_cat_choice:=match collapse_concat with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition collapse_path_sum:exp 64:=Op asm.Add[Const(n2w 1);collapse_child_len].
Theorem collapse_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz15.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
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
End Qza9e.

Module Qza9f.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza86 Qza89 Qz3ab Qz3ae Qz1c6 Qz335 Qza8a.
Import Qz3af Qza9e.
Theorem collapse_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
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
End Qza9f.

Module Qzaa0.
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
Import Qz2ef Qza96 Qza9b Qza9d Qza9f.
Theorem returning_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzaa0.

Module Qzaa1.
Import Qza3a.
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
Import Qz937 Qz9c Qz434 Qz934.
Import Qz93b Qza02.
Import Qz90a.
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
End Qzaa1.

Module Qzaa2.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.

Import Qzaa1 Qz733.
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
End Qzaa2.

Module Qzaa3.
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

Import Qza2 Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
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
End Qzaa3.

Module Qzaa4.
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
Import Qzaa3.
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
End Qzaa4.

Module Qzaa5.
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
Import Qza94 Qzaa2 Qzaa4.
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
End Qzaa5.

Module Qzaa6.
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
Import Qzaa0 Qzaa5 Qza94.
Theorem returning_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzaa6.

Module Qzaa7.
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
Import Qzb1 Qza90 Qza91 Qz3a8.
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
End Qzaa7.

Module Qzaa8.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.
Import Qz7ca Qzaa6 Qzaa2.
Import Qza90 Qza91 Qza93 Qzaa7 Qz44f Qz91d.
Lemma leave_branch_descent {F}(s t:state 64 F)h hp live kinds hdr n key len lev fs j q child:
branch_descent_state t h hp live kinds hdr n key len lev fs j q child ->
branch_descent_state (leave_local s t(strlit "k")) h hp live kinds hdr n key len lev fs j q child.
Proof.
intros(J & In & N & L & Go & T & K & Len & Rest);unfold branch_descent_state;cbv zeta;split;[exact J|split;[exact In|]].
repeat first[exact Rest|split;[apply leave_word;[discriminate|assumption]|]].
Qed.
Theorem proper_branch_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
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
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz15.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
let arm:=eval hnf in delete_branch_arm in change(evaluate(arm,u)=(None,z))in Run;change(reached Qz15.entry_call start arm u)in Hit.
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
End Qzaa8.

Module Qzaa9.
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
Import Qza90 Qza91 Qza93 Qzaa8 Qz44f.
Theorem proper_branch_iteration {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_loop s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
has_word s(strlit "go")(n2w 1) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
exists u j q,reached Qz15.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\clock u<clock s /\
w2n(level+n2w 1)%w=w2n level+1 /\w2n(level+n2w 1)%w<=w2n len /\
branch_descent_state u h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At P In Kind Nz Buf Table Low N Key Len Lv Less Go Sp Floor Top Stack Frames E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
unfold erase_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Site:reached Qz15.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ E)as CU.
destruct(proper_branch_row start(dec_clock s)u h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site P In Kind Nz Buf Table Low N Key Len Lv Less Sp Floor Top Stack Frames Row ltac:(lia))as(j & q & Result).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(Sum:w2n(level+n2w 1)%w=w2n level+1)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt len);lia]).
exists u,j,q;split;[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|split;[exact E|split;[lia|split;[exact Sum|split;[lia|exact Result]]]]].
Qed.
End Qzaa9.

Module Qzaaa.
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
Import Qza90 Qza91 Qza93 Qzaa9 Qz44f Qza81.
Definition saved_branch_cursor {F}(s:state 64 F)h hp live kinds hdr key len fs node level sp:=
live_child live node /\has_word s(strlit "node")node /\has_word s(strlit "level")level /\w2n level<=w2n len /\
has_word s(strlit "go")(n2w 1) /\has_word s top_key(saved_top fs) /\has_word s(strlit "key")key /\has_word s(strlit "klen")len /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\saved_stack_at s(w2n sp)fs /\
split_path_pool s h hp live kinds /\sponge_block_table s hdr /\List.Forall(saved_frame_data s h hp live kinds)fs /\split_buffer s h hp live kinds key len.
Definition is_saved_branch f:=match f with saved_branch _ _ _=>True|_=>False end.
Definition branch_chain_end (kinds:word 64->trie_block_kind)(node level len:word 64):=node=n2w 0 \/kinds node<>branch_block \/level=len.
Theorem follow_branch_chain {F}(start:state 64 F) h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->w2n hdr<=w2n h ->
forall s t fs node level sp,reached Qz15.entry_call start erase_loop s ->evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
exists u extra next lev top,reached Qz15.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\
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
End Qzaaa.

Module Qzaab.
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
Import Qza90 Qza91 Qzaa7 Qza8e Qz3a8.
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
End Qzaab.

Module Qzaac.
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
Import alignment.
Import Qz924 Qza84.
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
End Qzaac.

Module Qzaad.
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
Import Qza97 Qz3af Qza99 Qzd5 Qzd7 Qza9a.
Import Qza9b Qzaac.
Theorem installed_borrowed_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz15.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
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
End Qzaad.

Module Qzaae.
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
Import Qz908 Qz398 Qz907 Qz3af Qz3d4.
Theorem split_allocated_extension {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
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
apply(Qz936.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
End Qzaae.

Module Qzaaf.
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
Theorem tail_retained_leaf {F}(start s t:state 64 F) h hp live kinds x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp leaf_block.
Proof.
intros args p M B At Pool Buf X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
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
destruct(split_allocated_extension start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
rewrite End;split;[exact R|eapply retained_fresh_root;[exact Pool|exact P|exact Buf1]].
Qed.
End Qzaaf.

Module Qzab0.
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
Import Qz3b1 Qza9c Qza9b Qz3af.
Import Qza8f Qzaaf.
Theorem retained_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block) \/
(kinds child<>branch_block /\reached Qz15.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz15.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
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
End Qzab0.

Module Qzab1.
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
Import Qz907 Qz3b1 Qz3af Qz335 Qza88 Qza9c.
Import Qza9e Qzaaf Qza8f.
Theorem retained_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp(kinds child).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz15.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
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
End Qzab1.

Module Qzab2.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza86 Qza89 Qz3ab Qz3ae Qz1c6 Qz335 Qza8a.
Import Qz3af Qza9e.
Import Qza85 Qzab1 Qza8f Qzaac Qza81.
Theorem retained_collapse_concat {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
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
End Qzab2.

Module Qzab3.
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
Import Qz2ef Qza96 Qza9b Qza9d Qza9f.
Import Qza8f Qzaad Qzab0 Qzab2.
Theorem retained_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzab3.

Module Qzab4.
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

Import Qz3b4 Qz86b Qz3ab.

Import Qz3b3 Qz3b2 Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qz3d4 Qza8d Qzaa0 Qzab3 Qza8f Qzaaf Qza88 Qza8c Qz386 Qzd2.
Lemma empty_split_buffer {F}(s:state 64 F)h hp live kinds key:split_buffer s h hp live kinds key(n2w 0).
Proof. split;[split;[left;reflexivity|]|];intros a(j & Bound & _);change(j<0)in Bound;lia. Qed.
Theorem collapse_return_cases {F}(start s t:state 64 F) h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start collapse_cases s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_cases,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\
sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low N Id Small E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
let body:=eval hnf in collapse_cases in change(reached Qz15.entry_call start body s)in At;change(evaluate(body,s)=(Some(panSem.Return ret),t))in E.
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
End Qzab4.

Module Qzab5.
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

Import Qza2 Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qzab4 Qza8f.
Theorem returning_branch_scan {F}(start s t:state 64 F)h hp live kinds hdr node ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(function_body guestFn__collapse_branch)s ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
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
End Qzab5.

Module Qzab6.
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
Import Qzaa3.
Import Qzab5 Qza8f.
Theorem returning_branch_call {F}(start s t:state 64 F)h hp live kinds hdr node arg lower:
let call:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[arg] in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start call s ->eval s arg=Some(ValWord node) ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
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
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzab6.

Module Qzab7.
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
Import Qza90 Qza91 Qzaa7 Qza8e Qzaab Qza8f Qzab6 Qzf3 Qz3a8 Qzb1.
Lemma returning_branch_guard {F}(s:state 64 F)q w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word(n2w 3) ->eval s frame_kind_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros T Cell G;unfold frame_kind_guard in G;set(e:=panLang.Load One(increment top_key(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R)in G;injection G as <-;reflexivity.
Qed.
Theorem saved_branch_unwind_step {F}(start s t:state 64 F)h hp live kinds hdr low q node idx child fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_unwind s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->live_child live child ->w2n idx<16 ->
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
End Qzab7.

Module Qzab8.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz89c Qz87a Qz87e.
Import Qz3aa.
Import Qz8ba.
Import Qzf3.
Definition delete_unwind_observer(p:prog 64):bool:=match p with
|While _ (Dec k _ _ _) => bool_decide(k=strlit "fnode")
|_=>false end.


Example delete_unwind_excludes_writers:forallb(excluded_entry delete_unwind_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_unwind_excludes_initializers:forallb(excluded_entry delete_unwind_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_unwind_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call s lower ->saved_pair_words Qz15.entry_call s lower ->
reached Qz15.entry_call s (While stack_guard erase_unwind) u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena delete_unwind_observer s u (While stack_guard erase_unwind) lower delete_unwind_excludes_writers delete_unwind_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qzab8.

Module Qzab9.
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
Import Qza90 Qza91 Qzab7 Qzab8 Qzaaa Qzf3.
Definition saved_unwind_inputs {F}(s:state 64 F)h hdr low fs:=
exists hp live kinds r,split_path_pool s h hp live kinds /\sponge_block_table s hdr /\
live_child live r /\(r=n2w 0 \/kinds r<>hashed_block) /\has_word s(strlit "res")r /\has_word s top_key(saved_top fs) /\
saved_stack_at s low fs /\List.Forall(saved_frame_data s h hp live kinds)fs.
Theorem unwind_branch_chain {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall extra fs s t,List.Forall is_saved_branch extra ->saved_unwind_inputs s h hdr low(extra++fs) ->
reached Qz15.entry_call start(While stack_guard erase_unwind)s ->evaluate(While stack_guard erase_unwind,s)=(None,t) ->lower<=clock t ->
exists u,saved_unwind_inputs u h hdr low fs /\reached Qz15.entry_call start(While stack_guard erase_unwind)u /\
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
+ assert(Site:reached Qz15.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz15.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
destruct(saved_branch_unwind_step start(dec_clock s)mid h hp live kinds hdr low q node idx child(rest++fs)lower M B Prior Saved Site Pool In Kind Valid Small T Low ltac:(lia)Floor Stack Top R Row ltac:(lia))as(r & k & Out & Tags & Root & T2 & Parent & St).
destruct(retained_stack_data (dec_clock s)mid h hp live kinds r k(rest++fs) Root Rem)as(nh & more & ks & P & L & Tag & Fr).
assert(Ready:saved_unwind_inputs mid h hdr low(rest++fs)).
{ exists nh,more,ks,r;split;[exact P|split;[exact T2|split;[right;exact L|split;[right;rewrite Tag;destruct Tags as[->|[->| ->]];discriminate|exact(conj Out(conj Parent(conj St Fr)))]]]]. }
destruct(IH fs mid t Tail Ready Next E Time)as(u & Final & Reached & End & Cu).
pose proof(evaluate_clock _ _ _ _ Row)as Cr;change(clock mid<=clock s-1)in Cr.
exists u;split;[exact Final|split;[exact Reached|split;[exact End|lia]]].
Qed.
End Qzab9.

Module Qzaba.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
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
End Qzaba.

Module Qzabb.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.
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
End Qzabb.

Module Qzabc.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.
Import Qz7ca Qzaa6 Qzaa2.
Theorem returning_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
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
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz15.entry_call start p u)in Site.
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
End Qzabc.

Module Qzabd.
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
Import Qzaa0 Qzaa5 Qza94.
Import Qzab3 Qza8f.
Theorem retained_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzabd.

Module Qzabe.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.
Import Qz7ca Qzaa6 Qzaa2.
Import Qz91d Qzabd Qza8f.
Theorem retained_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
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
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz15.entry_call start p u)in Site.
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
End Qzabe.

Module Qzabf.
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
Import Qzaaa Qzab9 Qza90 Qza91 Qzaa7 Qz944 Qzaba Qzabb Qzabc Qzabe.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n hdr<=w2n h ->w2n hp<=w2n sp ->w2n hp<=scratchStart ->scratchStart<=w2n sp ->
reached Qz15.entry_call start erase_step s ->saved_branch_cursor s h hp live kinds hdr key len fs node lev sp ->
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
End Qzabf.

Module Qzac0.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza81.
Import Qzaac Qza85 Qz3ab.
Theorem installed_concat_buffers {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start(function_body guestFn_nibbles_concat)s ->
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
End Qzac0.

Module Qzac1.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3ab Qz3ae Qza88 Qz754 Qz335.
Import Qz1c6 Qza89 Qza9c Qz907 Qz3b1.
Import Qzaaf Qza8f.
Theorem retained_leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_concat s ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_concat s ->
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
End Qzac1.

Module Qzac2.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza86 Qza89 Qz3ab Qz3ae Qz1c6 Qz335 Qza8a.
Import Qza8f Qzac0 Qzac1.
Theorem retained_finish_concat {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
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
End Qzac2.

Module Qzac3.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz12c Qza8b Qz3ab Qz3ae Qz3ac Qz754 Qz1c6.
Import Qzac2 Qza8f Qza8c.
Theorem retained_path_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(function_body guestFn__delete_ext_finish)s ->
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
End Qzac3.

Module Qzac4.
Import Qza3a.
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
Import Qz937 Qz9c Qz434 Qz934.
Import Qz93b Qza02.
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
End Qzac4.

Module Qzac5.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qzc7 Qz171 Qz99 Qz3a7 Qzd2 Qz1d9 Qz9c Qzac4 Qz3ac Qz3ab Qzb1.
Import Qza8f.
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
End Qzac5.

Module Qzac6.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3ab Qz3ac Qz3b5 Qz3b4.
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
End Qzac6.

Module Qzac7.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qzb1 Qzf3 Qzac6 Qz3a8 Qz3b5 Qz87f.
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
End Qzac7.

Module Qzac8.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3ab Qz3ae Qza88 Qz754 Qz335.
Import Qz1c6 Qza89 Qza9c Qz907 Qz3b1.
Theorem extension_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_concat s ->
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
End Qzac8.

Module Qzac9.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qza86 Qza89 Qz335 Qza8a.
Import Qz12c Qza8b Qz3ae Qz3ac Qz754 Qz1c6.
Import Qz3b4 Qz86b Qz3ab.
Import Qzb1 Qzf3 Qzac6 Qz3a8 Qz3b5 Qz87f.
Import Qzac7.

Import Qzac8 Qza8c.
Theorem extension_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(function_body guestFn__delete_ext_finish)s ->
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
End Qzac9.

Module Qzaca.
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
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.
Import Qzac3 Qzac5 Qza8f Qzac9.
Theorem retained_extension_finish_call {F}(start s t:state 64 F) h hp live kinds hdr q parent node seg sl child lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start ext_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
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
assert(Site:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzaca.

Module Qzacb.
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
Import Qza90 Qza91 Qzaa7 Qzab9 Qza8f Qzaca Qzac7 Qzf3 Qz3a8 Qzb1.
Theorem saved_extension_unwind_step {F}(start s t:state 64 F)h hdr low q node seg sl fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->reached Qz15.entry_call start erase_unwind s ->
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
End Qzacb.

Module Qzacc.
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
Import Qz8c4.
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
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2f9 Qz545.
Import Qz942 Qza40 Qza02.
Import Qz918 Qz896 Qz2fa Qz9d Qza1.
Import Qza41.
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
assert(Call:Qz1d0.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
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
End Qzacc.

Module Qzacd.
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
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Import Qzacc Qza80.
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
End Qzacd.

Module Qzace.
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
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qzaaa Qza92 Qz8b7.
Theorem saved_extension_descent {F}(start s t:state 64 F)h hp live kinds hdr key len node level seg sl sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(allocating_push true)s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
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
End Qzace.

Module Qzacf.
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
Import Qza7f.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qzaaa Qza80.
Lemma after_push_cursor {F}(s t:state 64 F)h hp live kinds hdr key len fs node level sp:
after_extension_push s t ->saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
saved_branch_cursor t h hp live kinds hdr key len fs node level sp.
Proof.
intros (State & Loc)(In & Nd & Lv & Le & Go & Top & K & Len & Sp & Stack & Pool & Tab & Frames & Buf).
assert(W:forall k w,~List.In k extension_temporaries ->has_word s k w ->has_word t k w)by(intros k w Ne H;unfold has_word;rewrite Loc by exact Ne;exact H).
split;[exact In|split;[apply W;[cbn;intuition discriminate|exact Nd]|split;[apply W;[cbn;intuition discriminate|exact Lv]|split;[exact Le|split;[apply W;[cbn;intuition discriminate|exact Go]|split;[apply W;[cbn;intuition discriminate|exact Top]|split;[apply W;[cbn;intuition discriminate|exact K]|split;[apply W;[cbn;intuition discriminate|exact Len]|]]]]]]]].
rewrite State at 1;split;[exact Sp|]. rewrite State;exact(conj Stack(conj Pool(conj Tab(conj Frames Buf)))).
Qed.
End Qzacf.

Module Qzad0.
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
Import Qzaaa Qzacd Qzace Qzacf Qza8a Qzaa7 Qza92.
Theorem saved_extension_arm {F}(start s t:state 64 F)h hp live kinds hdr key len node level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start ext_delete_arm s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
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
End Qzad0.

Module Qzad1.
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

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856.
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
Import Qz909 Qz8c1 Qz2fc Qz706.
Import Qz933 Qz102 Qz8e.
Import Qz936 Qz92f Qz938 Qz926.
Import Qza02 Qz11 Qz96 Qz8e9.
Import Qz942 Qz94a Qza69 Qza6a.
Import Qza94.
Import Qz7ca Qzaa6 Qzaa2.
Import Qza90 Qza91 Qza93 Qzaa7 Qz44f Qz91d.
Import Qzad0 Qzacf Qzaaa Qzab9 Qza80.
Theorem saved_extension_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start erase_step s ->live node ->kinds node=extension_block ->node<>n2w 0 ->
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
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz15.entry_call start p u)in Site.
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
End Qzad1.

Module Qzad2.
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
Import Qzaaa Qzabf Qzab9 Qza90 Qza91 Qza81 Qzf3.
Import Qzad1.
Theorem descend_saved_stack {F}(start:state 64 F)h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->w2n hdr<=w2n h ->
forall initial mid initial_fs n l ptr,reached Qz15.entry_call start erase_loop initial ->evaluate(erase_loop,initial)=(None,mid) ->lower<=clock mid ->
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
assert(Site:reached Qz15.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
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
End Qzad2.

Module Qzad3.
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
Theorem unwind_saved_stack {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall fs s t,saved_unwind_inputs s h hdr low fs ->reached Qz15.entry_call start(While stack_guard erase_unwind)s ->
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
* assert(Site:reached Qz15.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz15.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
apply(IH mid t);[apply(saved_extension_unwind_step start(dec_clock s)mid h hdr low q node seg len fs lower M B Prior Saved Low Floor Site);[intros hp2 H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp2))in H;rewrite Heap in H;injection H as <-;exact Cap|exact Cur|exact Row|lia]|exact Next|exact E|exact Time].
+ destruct(unwind_branch_chain start h hdr low lower M B Prior Saved Low Floor [saved_branch q node idx]fs s t ltac:(constructor;[exact I|constructor]) Cur At E Time)as(mid & Ready & Next & Tail & _).
exact(IH mid t Ready Next Tail Time).
Qed.
End Qzad3.

Module Qzad4.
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
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz89b Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz881 Qz884 Qz8b9 Qz8ba Qzaf Qzb2 Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qza1 Qz70 Qzf3 Qz1f Qz2c0.
Import Qz8be Qz8b5 Qzb1 Qz343 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.


Import Qz258.
Import Qz86b.
Import Qz702 Qz2f7 Qz2f8 Qz2f4 Qz100 Qza2.
Import Qz8e7.
Import Qz929 Qz8e8.
Import Qz8eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc7 Qz1e2.
Import Qz927 Qz928 Qzb0 Qz2c1.
Import Qz939 Qz926 Qz936 Qz925 Qz92a Qz942 Qz923 Qz92b Qz545 Qz854 Qz856 Qz91e.
Import Qza63 Qza02.
Import Qza6c.
Import Qz754 Qza6d.
Import Qz8e9 Qz8ba Qz1e3.
Import Qz7ca Qza72.
Import Qzad2 Qzad3 Qza90 Qzaaa Qza91 Qza81.
Theorem saved_delete_body {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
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
End Qzad4.

Module Qzad5.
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
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz89b Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz881 Qz884 Qz8b9 Qz8ba Qzaf Qzb2 Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qza1 Qz70 Qzf3 Qz1f Qz2c0.
Import Qz8be Qz8b5 Qzb1 Qz343 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.


Import Qz258.
Import Qz86b.
Import Qz702 Qz2f7 Qz2f8 Qz2f4 Qz100 Qza2.
Import Qz8e7.
Import Qz929 Qz8e8.
Import Qz8eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc7 Qz1e2.
Import Qz927 Qz928 Qzb0 Qz2c1.
Import Qz939 Qz926 Qz936 Qz925 Qz92a Qz942 Qz923 Qz92b Qz545 Qz854 Qz856 Qz91e.
Import Qza63 Qza02.
Import Qz61d Qz754 Qza6e Qza6d.
Import Qza6f Qz7ca Qz8e9.
Import Qzad4.
Theorem saved_delete_wrapper {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start delete_wrapper s ->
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
assert(Visit:reached Qz15.entry_call start body(set_locals pars(dec_clock caller))).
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
End Qzad5.

Module Qzad6.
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
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz89c Qz30f.
Import Qz89b Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz881 Qz884 Qz8b9 Qz8ba Qzaf Qzb2 Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8bc Qz9d Qza1 Qz70 Qzf3 Qz1f Qz2c0.
Import Qz8be Qz8b5 Qzb1 Qz343 Qz885 Qz8c0 Qz8bf Qz87e.
Import Qz8c8 Qz99 Qz3d4.


Import Qz258.
Import Qz86b.
Import Qz702 Qz2f7 Qz2f8 Qz2f4 Qz100 Qza2.
Import Qz8e7.
Import Qz929 Qz8e8.
Import Qz8eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc7 Qz1e2.
Import Qz927 Qz928 Qzb0 Qz2c1.
Import Qz939 Qz926 Qz936 Qz925 Qz92a Qz942 Qz923 Qz92b Qz545 Qz854 Qz856 Qz91e.
Import Qza63 Qza02.
Import Qz8e9 Qza6f Qza6d Qz943.
Import Qz1e3 Qz7ca.
Import Qzad5.
Theorem saved_delete_setter {F}(start s t:state 64 F) h node hdr lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start setter_delete s ->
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
End Qzad6.

Module Qzad7.
Import Qza3a.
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
Import Qz90d Qzaa1.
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
End Qzad7.

Module Qzad8.
Import Qza3a.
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
Import Qzad7 Qz90e Qz90c Qz90d Qz434 Qz2fb Qz2fc Qz94a Qza1 Qza2.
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
End Qzad8.

Module Qzad9.
Import Qza3a.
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
Theorem framed_stored_branch_dispatch (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz15.entry_call start insert_choice s ->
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
End Qzad9.

Module Qzada.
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
Import Qz8c4.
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
Import Qz934 Qz8e9 Qz9c Qz9d.
Import Qz704.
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
End Qzada.

Module Qzadb.
Import Qza3a.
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
Theorem framed_stored_root_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzadb.

Module Qzadc.
Import Qza3a.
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
Import Qz93a Qz90a Qz88c Qz88d Qz88b Qz88a.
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
Import Qz434 Qzac4 Qz93b Qz702.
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
End Qzadc.

Module Qzadd.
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
Import Qz89b Qz8e8.
Definition insert_arm_path:=[binding_tail;declaration_tail;seq_first;conditional_no].
Example insert_arm_origin:unique_route insert_arm_path (calls_named(strlit "_mpt_insert_node")) setter_body insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem insertion_arm_encoded_key {F}(start s:state 64 F):
code start=guest_table ->(forall st,reached Qz15.entry_call start setter_body st ->conversion_start st) ->
reached Qz15.entry_call start insert_set_call s ->setter_encoded_key s.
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
End Qzadd.

Module Qzade.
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
Import Qz8e8 Qz8eb.
Import Qz909.
Import Qzadd Qz89c Qz8a0 Qz89d.
Definition insert_body_marker(p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Example insert_body_single_call:called_once insert_body_marker(strlit "_mpt_insert_node")insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition insert_args:=match insert_set_call with panLang.Call _ _ es=>es|_=>[] end.
Theorem reached_insert_entry_operands {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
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
End Qzade.

Module Qzadf.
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
Import Qz8df.
Import Qz8e0.
Import Qz100 Qz8e Qz304 Qzade Qz2f4 Qz70a Qz709 Qz704 Qz8b8 Qz90f.
Definition insert_loop_mark(p:prog 64):=match p with While _ (Dec r _ _ (Dec n _ _ (Dec k _ _ _)))=>
bool_decide(r=strlit "r") &&bool_decide(n=strlit "next_node") &&bool_decide(k=strlit "next_slot")|_=>false end.
Definition insert_spine_mark(p:prog 64):=match p with Seq a _=>insert_loop_mark a|_=>false end.
Example insert_loop_sites:origins_checked insert_loop_mark(immediate_mark insert_loop_mark)no_origin /\
guest_sites(immediate_mark insert_loop_mark)Qz15.entry_call=[insertion_tail;While descent_guard insert_row] /\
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
End Qzadf.

Module Qzae0.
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
Import Qz8e8 Qz8eb.
Import Qz909.
Import Qzadd Qz89c Qz8a0 Qz89d.
Import Qzade.
Lemma reached_insert_node_word {F}(start s:state 64 F):mapped start ->
reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->exists node,has_word s(strlit "node")node.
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
End Qzae0.

Module Qzae1.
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
Import Qz8df.
Import Qz8e0.
Import Qz100 Qz8e Qz304 Qz2f4 Qz70a Qz709 Qz704 Qz8b8 Qz90f.
Import Qzadf Qzae0 Qzade Qz8a0 Qz5cd Qz258.
Lemma initial_insert_inputs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start insertion_tail s ->live_insert_inputs s.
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
reached Qz15.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/live_insert_inputs s.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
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
End Qzae1.

Module Qzae2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Ast.
Import Qzd Qz99 Qzc7 Qz8e Qz1d5 Qz1d2 Qz1d4 Qz128 Qzb0 Qz17.
Import list.
Import Qz2f9 Qzc4 Qz2f7.
Import Qz2fa Qz2f8 Qz22 Qzb2 Qz96.
Local Opaque evaluate guest_table.
Import Qz2fb Qz9d Qzcb Qz70.
Import Qz197 Qz2fd Qz2fc.
Import Qz2fe.
Import Qz1e Qz300 Qz301 Qz1dd Qzf3 Qz21f Qz6f Qzeb.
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
assert(Site:Qz1d0.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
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
End Qzae2.

Module Qzae3.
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
Import Qz8df.
Import Qz8e0.
Import Qz100 Qz8e Qz304 Qz2f4 Qz70a Qz709 Qz704 Qz8b8 Qz90f.
Import Qzadf Qzae0 Qzade Qz8a0 Qz5cd Qz258.
Import Qzae2 Qz2fd Qz2f3 Qzc.
Import lemmas.
Lemma initial_insert_remaining {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start insertion_tail s ->remaining_at s "level"<=local_index s "klen".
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
reached Qz15.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/remaining_at s "level"<=local_index s "klen".
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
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
+ assert(SiteRow:reached Qz15.entry_call start insert_row(dec_clock before)).
{ eapply reached_child;[exact At|eapply while_body_run;eassumption]. }
destruct(modular_row_progress_weak Qz15.entry_call start (positive_extension_choice_weak _ _ (proj1 M)) _ _ SiteRow Run) as[Off|Bound];[left;exact Off|right].
change(remaining_at s "level"<=remaining_at before "level") in Bound.
assert(K:local_index s "klen"=local_index before "klen").
{ unfold local_index,ordered_index;rewrite(framed_sound (strlit "klen") insert_row eq_refl _ _ _ Run I);reflexivity. }
lia.
Qed.
Theorem reached_insert_level_bound {F}(start s:state 64 F) level len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->w2n level<=w2n len.
Proof.
intros M B Site Go L K;destruct(reached_insert_remaining start s M B Site) as[Off|Bound].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- unfold remaining_at,local_index,ordered_index in Bound;rewrite L,K in Bound;cbn [ValWord] in Bound;rewrite ?K in Bound;change(w2n((n2w(w2n len):word 64)-level)%w<=w2n len) in Bound;rewrite n2w_w2n in Bound.
pose proof(WORD_SUB_SUB2 len level) as E;apply(f_equal w2n) in E;rewrite word_sub_w2n in E by(apply WORD_LS;exact Bound);lia.
Qed.
End Qzae3.

Module Qzae4.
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
Import Qz8df.
Import Qz8e0.
Import Qz100 Qz8e Qz304 Qz2f4 Qz70a Qz709 Qz704 Qz8b8.
Import Qzadf Qzae0 Qzade Qz8a0 Qz5cd Qz258.
Import Qzae1 Qz3eb Qz90f Qzae3.
Lemma initial_level_shape {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start insertion_tail s ->slot_shape s(strlit "level")=Some One.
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
reached Qz15.entry_call start(While descent_guard insert_row)s ->slot_shape s(strlit "level")=Some One.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->insertion_key_operands s.
Proof.
intros M B At Go;destruct(reached_insert_loop_inputs start s M B At) as[Off|(key & len & floor & ptr & size & Cur & K & Kl & P & V & Slice & Cap)].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- pose proof(reached_insert_level_shape start s M B At) as Shape;unfold slot_shape in Shape.
destruct(FLOOKUP(locals s)(strlit "level")) as[v|] eqn:L;[|discriminate];injection Shape as Sh.
destruct(shaped_one v Sh) as[level ->]. exists key,len,level,floor,ptr,size.
exact(conj K(conj L(conj Kl(conj P(conj V(conj Slice(reached_insert_level_bound start s level len M B At Go L Kl))))))).
Qed.
End Qzae4.

Module Qzae5.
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
Definition internal_insertion_loop {F}(start:state 64 F) h hdr lower:=forall s t hp live kinds node key len ptr size,
reached Qz15.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "node")node ->
has_word s(strlit "result")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->split_path_pool s h hp live kinds ->
live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem internal_insertion_body {F}(start s t:state 64 F) h hp live kinds node key len ptr size ret hdr lower:
internal_insertion_loop start h hdr lower ->reached Qz15.entry_call start(function_body guestFn__mpt_insert_node)s ->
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
End Qzae5.

Module Qzae6.
Import Qza3a.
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
End Qzae6.

Module Qzae7.
Import Qza3a.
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
Import Qzadc Qz910 Qz707.
Lemma indexed_slot_structural live kinds a:indexed_child_slot live kinds a ->structural_cell kinds live a.
Proof. intros(n & In & [(K & ->)|(K & i & Small & ->)]);exists n;split;[exact In|right;rewrite K;reflexivity|exact In|right;rewrite K;exists i;auto]. Qed.
Theorem framed_running_branch_slot_frame (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz15.entry_call start insert_choice s ->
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
End Qzae7.

Module Qzae8.
Import Qza3a.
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
Theorem framed_indexed_interior_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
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
End Qzae8.

Module Qzae9.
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
Definition indexed_interior_insert_loop {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds root slot child key len level ptr size,
reached Qz15.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->
has_word s(strlit "result")root ->has_word s(strlit "slot")slot ->has_word s(strlit "node")child ->memory s slot=Word child ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->live root ->live_child live child ->indexed_child_slot live kinds slot ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem indexed_branch_root_loop {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_interior_insert_loop start h hdr lower ->
reached Qz15.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->has_word s(strlit "slot")(n2w 0) ->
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
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_root_branch_row start(dec_clock s)u h hp live kinds hdr node key len level ptr size M Site Pool In Kind Nz N Slot Buf Keys Bound Low Table Row)as(P & T & KeyB & Result & Act).
destruct Act as[Off|(i & Small & On & Sl & Nd & Ch)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists node;split;[exact Result|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))|exact T]].
+ assert(Next:reached Qz15.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=slot_address node i)in *;set(child:=theWord(memory u slot))in *.
apply(Later u t hp live kinds node slot child k l lev v n Next On Result Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact In|exact Ch|exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qzae9.

Module Qzaea.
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
Theorem assigning_retained_index_leaf {F}(start s t:state 64 F) h hp live kinds hdr key len level dst:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
has_word t dst hp /\retained_path_root s t h hp live kinds hp leaf_block /\sponge_block_table t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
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
End Qzaea.

Module Qzaeb.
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
Lemma indexed_child_slot_inherited (live more:word 64->Prop)(kinds ks:word 64->trie_block_kind) slot:
(forall n,live n ->more n /\ks n=kinds n) ->indexed_child_slot live kinds slot ->indexed_child_slot more ks slot.
Proof. intros Grow(n & In & Cases);destruct(Grow n In)as(M & K);exists n;rewrite K;auto. Qed.
Theorem indexed_interior_null_row {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->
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
End Qzaeb.

Module Qzaec.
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
Import Qz908 Qz398 Qz907 Qz3af Qz3d4.
Import Qz93f Qzaaf Qza8f.
Theorem retained_leaf_split_end {F}(start s t:state 64 F) h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_end s ->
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
End Qzaec.

Module Qzaed.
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
Import Qz940 Qzaec Qza8f.
Theorem retained_leaf_split_binding {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_bind s ->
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
End Qzaed.

Module Qzaee.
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
Import Qz942 Qzaed Qza8f.
Theorem retained_leaf_prefix {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start leaf_split_prefix s ->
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
unfold lookup_code in Look;rewrite Qz2fa.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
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
End Qzaee.

Module Qzaef.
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
Import Qz937 Qz9c Qz434 Qz934.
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
End Qzaef.

Module Qzaf0.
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
Import Qz44f.
Import Qz8e9 Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qz8ea Qz101 Qzb0 Qz8a.
Import Qz8ef Qz8ee.
Import Qz926 Qz937.
Import Qzaef Qza8f Qz936.
Theorem retained_matched_leaf {F}(s t:state 64 F) h hp live kinds n ptr len ret:
code s=guest_table ->split_path_pool s h hp live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\retained_path_root s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz91d.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz3c6.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(pool_node_change_with_result s t h hp live kinds n [48;56] leaf_probe _ Pool In Offs E G Post W)as(Pt & Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End Qzaf0.

Module Qzaf1.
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
Theorem insert_retained_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn__insert_into_leaf)s ->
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
change(reached Qz15.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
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
End Qzaf1.

Module Qzaf2.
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
Lemma assign_retained_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,has_word t dst r /\retained_path_root s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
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
destruct(insert_retained_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & tag & -> & Post).
exists r,tag;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem retained_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_choice s ->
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
End Qzaf2.

Module Qzaf3.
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
Theorem indexed_interior_leaf_row {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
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
End Qzaf3.

Module Qzaf4.
Import Qza3a.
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
Import Qzae6 Qzadc Qzada Qz2f8 Qz702 Qzaeb.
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
End Qzaf4.

Module Qzaf5.
Import Qza3a.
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
Import Qz703 Qz90b Qz913 Qz911 Qza1 Qza2 Qz2fb Qzadc.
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
End Qzaf5.

Module Qzaf6.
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
Import Qz914 Qz61d Qz754 Qz8ae Qz856 Qz854.
Import Qz915 Qza8a Qz93a Qza8f Qza02 Qzd9 Qz936 Qz8e9.
Definition retained_suffix_update {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached Qz15.entry_call start split_suffix_body s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->
split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds rk rl ->sponge_block_table s hdr ->
has_word s(strlit "br")br ->has_word s(strlit "child")child ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(split_suffix_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Theorem retained_extension_split_body {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->
reached Qz15.entry_call start split_extension_body s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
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
End Qzaf6.

Module Qzaf7.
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
Theorem retained_split_wrap {F}(start s t:state 64 F) h hp live kinds hdr seg pl br:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start extension_wrap s ->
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
pose proof(split_extension_table start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(split_allocated_extension start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> & Pz & Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(retained_fresh_root s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t)) in Choice.
rewrite(assign_from_word _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End Qzaf7.

Module Qzaf8.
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
Theorem retained_extension_mismatch {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->reached Qz15.entry_call start extension_mismatch s ->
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
destruct(retained_extension_split_body start en z h hp live kinds hdr node (key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(split_buffer_suffix s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh & more & ks & Pz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(End:reached Qz15.entry_call start extension_wrap after) by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(retained_split_wrap start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(split_buffer_prefix s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r & tag & R & (endhp & final & tags & Pfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End Qzaf8.

Module Qzaf9.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz9a8 Qz2c1.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz9aa Qz829 Qz82b.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qzaf9.

Module Qzafa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz818 Qz5bd.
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
End Qzafa.

Module Qzafb.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz1c0 Qz7e9 Qz7e7 Qz5bd.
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
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz9ab.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists owner hp src frontier, mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\heap_ptr_at after hp /\
leaf_table_slot after owner 8 src /\live_heap_table after frontier src 20 24 /\
forall later,List.In later (List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,stored_record_table after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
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
End Qzafb.

Module Qzafc.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz9a8 Qz2c1.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz9aa Qz829 Qz82b.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qzafc.

Module Qzafd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qza1 Qz81e Qz83c Qz1b8 Qzd5.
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
End Qzafd.

Module Qzafe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz382 Qz432.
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
End Qzafe.

Module Qzaff.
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
Import Qz8a5 Qz45c Qz45a Qzed Qzaf Qz45b Qz459 Qz15 Qz11 Qz14 Qz1e2.
Import Qz8a6 Qz9f8 Qz7ce Qz348 Qz7d2 Qz5d4 Qz5d6 Qz1dd.
Example nibble_key_checked:
List.forallb(entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
keeps_key nibble_key after_mpt_calls after_mpt_startup=true /\
keeps_key nibble_key after_mpt_calls message_wrapper=true /\
List.forallb(excluded_entry message_entry_observer before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry message_entry_observer Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma before_wrapper_site {F} a b(s u:state 64 F):code s=guest_table ->
message_entry_observer(Seq a b)=false ->excludes_site message_entry_observer before_database_calls a=true ->
reached(Seq a b)s message_wrapper u ->exists t,evaluate(a,s)=(None,t) /\reached b t message_wrapper u.
Proof.
intros C Off Clean Path;assert(Mark:message_entry_observer message_wrapper=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1(proj2(proj2(proj2 nibble_key_checked)))) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qzaff.
