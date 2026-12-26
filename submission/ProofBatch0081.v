From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0005 ProofBatch0007 ProofBatch0010 ProofBatch0021 ProofBatch0020 ProofBatch0036 ProofBatch0045 ProofBatch0018 ProofBatch0040 ProofBatch0080 ProofBatch0032 ProofBatch0054 ProofBatch0022 ProofBatch0009 ProofBatch0014 ProofBatch0013 ProofBatch0023 ProofBatch0026 ProofBatch0025 ProofBatch0012 ProofBatch0035 ProofBatch0024 ProofBatch0034 ProofBatch0028 ProofBatch0072 ProofBatch0043 ProofBatch0060 ProofBatch0011 ProofBatch0039 ProofBatch0068 ProofBatch0062 ProofBatch0053 ProofBatch0046 ProofBatch0066 ProofBatch0056 ProofBatch0057 ProofBatch0078 ProofBatch0051 ProofBatch0044 ProofBatch0037 ProofBatch0038 ProofBatch0063 ProofBatch0055 ProofBatch0008 ProofBatch0058 ProofBatch0042 ProofBatch0041 ProofBatch0033 ProofBatch0067 ProofBatch0077 ProofBatch0061 ProofBatch0048 ProofBatch0064 ProofBatch0059 ProofBatch0073 ProofBatch0076 ProofBatch0049 ProofBatch0031 ProofBatch0074 ProofBatch0019 ProofBatch0070 ProofBatch0052 ProofBatch0050 ProofBatch0029 ProofBatch0047 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1b00.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f Qz40a Qz16e9.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz1ade Qz968 Qz965 Qz1afd Qz1adc Qz1ada Qz39b Qz10a8 Qz162.
Open Scope N_scope.
Local Opaque evaluate.

(* A suspended frame's refund packet in ownership form: its deletion table (handle at +136, ready, scratch
   order of the original arrays) and its log vector owned apart from the deletion cells. *)
Definition owned_packet {F}(s:state 64 F)(p:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p).




(* Consumer side: at the dispatch state u (same memory and memaddrs as s, heap floor no lower) the packet
   gives the ownership and readiness parts of owned_loop_sites. *)
Theorem owned_packet_parts {F}(s u:state 64 F) parent:
owned_packet s parent ->memory u=memory s ->memaddrs u=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals u)) ->
let dst:=load_table(memory u)parent 136 in
owned_merge_log u parent (deletion_log_cells u dst parent) /\
exists keys nodes ord cap size stride,deletion_ready u dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own) Mem Dom Mono dst.
assert(Dst:dst=tab)by(unfold dst,load_table;rewrite Mem;change(theWord(gas_cell s parent 136)=tab);rewrite P136;reflexivity).
rewrite Dst;split.
- assert(Cells:deletion_log_cells u tab parent=deletion_log_cells s tab parent)
by(unfold deletion_log_cells,bounded_deletion_cell,gas_cell;rewrite Mem;reflexivity).
rewrite Cells;exact(owned_log_memory s u parent _ Mem Own).
- exists keys,nodes,ord,cap,size,stride;split;[|exact Order].
apply(bounded_deletion_frame s u tab keys nodes ord cap size stride R Dom Mono).
intros a _;rewrite Mem;reflexivity.
Qed.

(* The cells an ownership-form packet reads: the deletion cells (handles +88/+136, table header, live nodes)
   and the log vector header. *)
Definition owned_packet_cell {F}(s:state 64 F)(p a:word 64):=
(exists tab,gas_cell s p 136=panSem.Word tab /\deletion_log_cells s tab p a) \/
(exists l,gas_cell s p 88=panSem.Word l /\exists i,List.In i [0;8;16] /\a=(l+n2w i)%w).

Lemma deletion_cells_transfer {F}(s t:state 64 F) tab p:
w2n tab+88<=dimword 64 ->(forall a,bounded_deletion_cell s tab a ->memory t a=memory s a) ->
forall a,deletion_log_cells t tab p a <->deletion_log_cells s tab p a.
Proof.
intros Room Keep.
assert(H40:gas_cell t tab 40=gas_cell s tab 40)by(unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by lia;lia).
assert(H80:gas_cell t tab 80=gas_cell s tab 80)by(unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by lia;lia).
intros a;unfold deletion_log_cells,bounded_deletion_cell;rewrite H40,H80;tauto.
Qed.

Theorem owned_packet_frame {F}(s t:state 64 F) p:
owned_packet s p ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s p a ->memory t a=memory s a) ->owned_packet t p.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest)) Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,deletion_log_cells s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|]].
exists l,data,count,c;split;[unfold gas_cell;rewrite Del by(left;reflexivity);exact P88|].
split;[unfold vector_words;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(deletion_cells_transfer s t tab p Room Bd x));exact Px|exact Wx].
Qed.
End Qz1b00.

Module Qz1b01.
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
Import Qz3 Qz5 Qz1 Qz49 Qz63 Qz2a6 Qza5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2ae Qz1aba Qzdb Qz7f.
Import Parameters.
Import Qz1ab4 Qz4c Qz4d Qz64 Qz15d.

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
Import Qz5 Qz1 Qz49 Qz4a Qz63 Qza5 Qz4c.
Import alignment.

Import Qz2a6 Qz1abb Qz1abc Qz4a.

Import Qz1af1.
Theorem scratch_deletion_constructor_cursor {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof. exact(scratch_deletion_constructor_full s t fp sp ret). Qed.
End Qz1b01.

Module Qz1b02.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import Qz1af3 Qz1b01.

(* published_deletion_aligned plus the scratch cursor at the table's original ord array. *)
Definition published_cursor_aligned {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab /\w2n tab+88<=w2n child /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\scratch_below t fp ord) /\
(empty_word t ->gas_cell t child 136=panSem.Word tab).

Lemma bound_cursor_aligned {F}:constructor_post (@published_cursor_aligned F) table_binding.
Proof.
intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & rv & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in Call end.
destruct(scratch_table_initial_count entry z fp sp (n2w 20)(n2w 4)rv (proj1 M) eq_refl eq_refl Fp Sp (proj1 Ord) Call)as(tab & -> & Count).
destruct(scratch_table_region entry z fp sp (n2w 20)(n2w 4)(ValWord tab) (proj1 M) eq_refl eq_refl Fp Sp (proj1 Ord) Call)
as(base & low & [= <-] & Lo & Hi & Ext & G & _).
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(pre:=st) in Put end.
assert(Ew:has_word pre(strlit "e")child /\has_word pre(strlit "del")tab /\has_word pre(strlit "msg")msg)
by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(stored_word pre u _ (Var Local(strlit "del")) _ _ (increment_eval pre _ child (n2w 136) Ew) Dw Put)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & Gu).
assert(Eu:has_word u(strlit "e")child)by(unfold has_word;rewrite L;exact Ew).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call M)).
assert(Au:scratch_below u fp tab).
{ exists low;rewrite Gu;change(globals pre)with(globals z);rewrite G,!FLOOKUP_UPDATE;auto. }
assert(Band:w2n tab<=w2n(tab+n2w 24)%w<w2n child+96)by(rewrite frame_slot_offset by lia;lia).
destruct(saved_deletion_count u last fp tab child (tab+n2w 24)%w ret Mu Au Eu Room Band Tail)as(Last & Kept).
exists tab,fp;split;[exact Last|split;[lia|split]].
- intro Floor;destruct(scratch_deletion_constructor_cursor entry z fp sp (ValWord tab) (proj1 M) Floor (proj1 Ord) Fp Sp eq_refl eq_refl Call)as(tab' & keys & nodes & ord & [= <-] & At & An & Layout & Fields & Cur & Fo).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split;[unfold scratch_table_order in *;intuition lia|split].
+ intros i w In;pose proof In as Bound;assert(i<=80)by(unfold deletion_header_words in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory last (tab+n2w i)%w=panSem.Word w).
destruct(saved_deletion_count u last fp tab child (tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)as(_ & Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
+ pose proof Layout as(L1 & L2 & L3 & L4 & L5);pose proof Ord as(O1 & O2);cbn in L2,L3,L4.
assert(Au2:scratch_below u fp ord).
{ exists ord;rewrite Gu;change(globals pre)with(globals z);split;[rewrite G,!FLOOKUP_UPDATE;auto|split;[exact Cur|lia]]. }
destruct(saved_deletion_count u last fp ord child tab ret Mu Au2 Eu Room ltac:(lia) Tail)as(Last2 & _).
exact Last2.
- intros(w & End).
assert(Gempty:FLOOKUP(globals last)(strlit "evm_empty")=FLOOKUP(globals u)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 1) after_table_store _ u last _ (proj1 Mu) Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals last)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
assert(Ar:scratch_below u fp child)by(destruct Au as(x & X & Y & H);exists x;split;[exact X|split;[exact Y|lia]]).
change(memory last (child+n2w 136)%w=panSem.Word tab).
rewrite(saved_deletion_handle u last fp child (child+n2w 136)%w ret Mu Ar (ex_intro _ w End) Eu).
+ exact Pub.
+ intros k [<-|[]];exists msg;unfold has_word;rewrite L;exact Mw.
+ split;[rewrite frame_slot_offset by lia;lia|reflexivity].
+ exact Tail.
Qed.

Theorem frame_new_cursor_aligned {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\published_cursor_aligned t child.
Proof.
apply(frame_new_observation published_cursor_aligned).
apply(constructor_prefix_post _ 4 after_bitmap eq_refl eq_refl).
exact bound_cursor_aligned.
Qed.

(* frame_open: the new frame's continuation record lies below the original ord array of its deletion table. *)
Theorem frame_open_cursor {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec tab fp,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\
FLOOKUP(globals t)frame_key=Some(ValWord fp) /\w2n tab+88<=w2n child /\(empty_word t ->gas_cell t child 136=panSem.Word tab) /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\w2n rec+104<=w2n ord).
Proof.
intros Map Ev Cont K Msg E.
destruct(frame_open_record_order s t ret (proj1 Map) E) as(_ & saved & CurSaved & EndOrder).
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_cursor_aligned entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & tab & fp & (sp & Fp & Sp & Ord) & Head & Fresh & Pub).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Fl:exists fl,(exists sp',FLOOKUP(globals u)frame_key=Some(ValWord fp) /\FLOOKUP(globals u)scratch_key=Some(ValWord sp') /\w2n fp<=w2n sp'<=w2n fl) /\
w2n fl<=w2n tab /\(scratchStart<=w2n fp ->exists keys nodes ord,fl=ord /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell u tab i=panSem.Word w))).
{ destruct(N.le_gt_cases scratchStart (w2n fp))as[Floor|No].
- destruct(Fresh Floor)as(keys & nodes & ord & At & An & Geom & Fields & (sp2 & Fp2 & Sp2 & Ord2)).
exists ord;split;[exists sp2;exact(conj Fp2(conj Sp2 Ord2))|split;[unfold scratch_table_order in Geom;cbn in Geom;lia|]].
intros _;exists keys,nodes,ord;auto.
- exists tab;split;[exists sp;exact(conj Fp(conj Sp Ord))|split;[lia|intros H;lia]]. }
destruct Fl as(fl & (sp' & Fpu & Spu & Ordu) & FlTab & FlFresh).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n fl) /\ (forall a,w2n fl<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z fl child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp' (conj Fpu(conj Spu Ordu)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved)) in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
pose proof(proj1 Cells)as Room.
assert(Gfp:FLOOKUP(globals z)frame_key=FLOOKUP(globals v)frame_key).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child,ptr,tab,fp;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
split;[exact(eq_trans Gfp Fp)|split;[exact Head|split]].
- intros(w & End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
change(memory z (child+n2w 136)%w=panSem.Word tab);rewrite Keep;[apply Pub;exists w;exact End|rewrite frame_slot_offset by lia;lia].
- intros Floor;destruct(FlFresh Floor)as(keys & nodes & ord & -> & At & An & Geom & Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|split;[exact Geom|split;[|exact Gap]]]].
intros i w In;pose proof In as Bound;assert(i<=80)by(unfold deletion_header_words in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory z (tab+n2w i)%w=panSem.Word w);rewrite Keep;[exact(Fields i w In)|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz1b02.

Module Qz1b03.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f Qz40a Qz16e9.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz1ade Qz968 Qz965 Qz1afd Qz1adc Qz1ada Qz39b Qz10a8 Qz162.

Import Qz1b00 Qz1b02.
Open Scope N_scope.
Local Opaque evaluate.

(* A frame pair's refund packet: owned_packet with the frame's continuation record below the original
   ord array of its deletion table (a static bound; the arrays may later relocate). *)
Definition pair_packet {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p) /\
w2n r+104<=w2n ord /\(forall l,gas_cell s p 88=panSem.Word l ->w2n tab+88<=w2n l).

Lemma pair_owned {F}(s:state 64 F) p r:pair_packet s p r ->owned_packet s p.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & _ & _);exists tab,keys,nodes,ord,cap,size,stride;auto. Qed.




(* Seed at the reached frame_open of the actual program. *)
Local Transparent guest_table.
Theorem installed_pair_packet input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->empty_word t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\handler_frame_cells child /\
(w2n child<=scratchEnd ->pair_packet t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]).
assert(Prev:continuation_word s)by(apply(installed_frame_words input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D At ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_cursor s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child & rec & tab & f & -> & _ & Cur & _ & Cells & Key & Ext & Pub & Fresh).
destruct(frame_open_log_table s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
rewrite(Pub Empty)in L136;injection L136 as <-.
destruct(frame_open_publishes_logs s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as <-.
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
assert(Heap:allocated_through sourceBase(globals t))by(exists hp;split;[exact Hpg|split;[exact Lo|rewrite limit_val,<-scratch_val;exact HpHi]]).
assert(Mt:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi.
destruct(Fresh Low)as(keys & nodes & ord & Al & An & Order & Fields & Rb).
pose proof(fresh_deletion_ready t tab keys nodes ord child Mt Order Fields Al An Hi Heap)as R.
pose proof(proj1 Cells)as Room.
pose proof(deletion_log_band t child hp tab keys nodes ord 4 20 24 Hpg R Order)as Band.
exists tab,keys,nodes,ord,4,20,24;split;[exact(Pub Empty)|split;[exact R|split;[exact Order|split;[|split;[exact Rb|]]]]].
2:{ intros l2 L2;rewrite G88 in L2;injection L2 as <-;lia. }
exists l',data',0,4;split;[exact G88|split;[exact(conj G0(conj G8 G16))|]].
split;[lia|split;[exact L24|split;[lia|split;[lia|split;[lia|]]]]].
pose proof Ord as Tab.
intros x Px Wx.
assert(Wl:w2n data'<=w2n x).
{ destruct Wx as[(i & I & ->)|(Wl & _)];[|exact Wl].
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
destruct Px as[->|[->|B]].
- rewrite frame_slot_offset in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal (@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by lia;lia.
+ rewrite frame_slot_offset in Wh by lia;lia.
- rewrite frame_slot_offset in Wl by lia;destruct Wx as[(i & I & E)|(_ & Wh)].
+ apply(f_equal (@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by lia;lia.
+ rewrite frame_slot_offset in Wh by lia;lia.
- destruct(Band x B)as[H|H];lia.
Qed.

(* Every cell a pair packet reads is either a relocated heap cell below the heap pointer, or lies at or
   above the pair's continuation record (so above any younger frame). *)
Lemma deletion_cell_floor {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
heap_ptr_at s hp ->deletion_ready s tab ok onodes oo oc size stride ->
scratch_table_order tab ok onodes oo parent stride oc ->
forall a,bounded_deletion_cell s tab a ->w2n a+8<=w2n hp \/w2n oo<=w2n a.
Proof.
intros Hp (keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab) a [Header|(ns & c & Small & V & C & Range)].
- right;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem pair_cells_above {F}(s:state 64 F) p r hp:
pair_packet s p r ->heap_ptr_at s hp ->frame_record p ->
forall a,owned_packet_cell s p a ->w2n a+8<=w2n hp \/w2n r+104<=w2n a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh) Hp (Pf & Roof & _) a A.
change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(p+n2w i)%w=w2n p+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_cell_floor s p hp tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;lia].
- pose proof(Lh l L)as Tl.
destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
right;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1b03.

Module Qz1b04.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f Qz16e9.
Import Qz1af3 Qz1af5 Qz1ac6 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz4b Qz162 Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.
Open Scope N_scope.
Local Opaque evaluate.

Definition log_heap_helpers:=map strlit ["memcpy";"lst_push"].
Definition log_heap_table:=fold_left add_arena_routine log_heap_helpers allocator_only.
Example log_heap_checked:arena_check log_heap_table (function_body guestFn_log_append)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem log_append_floor {F} low:@credit_effect(allocated_through low) F (function_body guestFn_log_append).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ log_heap_checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) log_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.

Lemma owned_footprint_iff {F}(s:state 64 F) p (P Q:footprint):
(forall a,Q a ->P a) ->owned_merge_log s p P ->owned_merge_log s p Q.
Proof.
intros Sub(l & data & count & cap & A & B & C & D & E & G & H & Disj);exists l,data,count,cap.
repeat(split;[assumption|]);intros x Qx W;exact(Disj x(Sub x Qx)W).
Qed.

(* The active frame's own packet survives a LOG append into its log. *)
Theorem active_log_packet {F}(s t:state 64 F) ev rec entry cursor rv:
pair_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->pair_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh) M Fr Hp Lim E Log Run.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|]]]].
- apply(owned_footprint_iff t ev P);[|exact Own'].
intros a A;exact(proj1(deletion_cells_transfer s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold gas_cell in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.
End Qz1b04.

Module Qz1b05.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10a8 Qz14c7 Qz10a7 Qz95b Qz39b Qz162 Qz4b Qz17 Qz46 Qz4d Qz4c Qzdb Qz3 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition vector_storage_frame {F}(s:state 64 F)l(P:footprint):=exists hp data n cap,
heap_ptr_at s hp /\vector_words s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n heap_limit /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem pushed_vector_storage_frame {F}(s z t:state 64 F)l P key e rv value:
mapped s ->vector_storage_frame s l P ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else heap_next hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt(if n<?cap then hp else heap_next hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists (if n<?cap then hp else heap_next hp(n2w(8*cap*2))),base,(n+1),capacity;split.
+ unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold vector_words,gas_cell in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End Qz1b05.

Module Qz1b06.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz4b Qz162 Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.

Import Qz1b04 Qz1aec Qz1af0 Qz1ac6 Qz1ab6 Qz16e9.
Open Scope N_scope.
Local Opaque evaluate.

(* The frame's log data stays clear of its deletion table: above the table header while in scratch, and
   (once grown into the heap) allocated and apart from the table's current arrays. *)
Definition data_clear {F}(s:state 64 F)(p tab:word 64) stride:=forall l data c,
gas_cell s p 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w c) ->c<dimword 64 ->
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
(w2n data<scratchStart ->forall i,i<c ->allocated_through(w2n data+8*i+8)(globals s) /\deletion_arrays_clear s tab stride(n2w(w2n data+8*i))).

Lemma clear_not_node {F}(s:state 64 F) tab ok on oo oc size stride (a x ns:word 64) c:
deletion_ready s tab ok on oo oc size stride ->deletion_arrays_clear s tab stride a ->
w2n a<=w2n x<w2n a+8 ->
c<134217728 ->gas_cell s tab 40=panSem.Word ns ->gas_cell s tab 80=panSem.Word(n2w c) ->
w2n ns<=w2n x ->w2n x<w2n ns+(c+1)*32 ->False.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & _) Clear Ax Small N40 C80 Lo Hi.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & _ & _ & Os).
destruct(Clear keys ns ord c (proj2 Ks) N40 (proj2 Os) C80 Small)as(_ & Apart & _).
unfold seg_apart in Apart;lia.
Qed.

Lemma ready_heap {F}(s:state 64 F) tab ok on oo oc size stride:
deletion_ready s tab ok on oo oc size stride ->exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & H & _ & B) & _).
exists hp;split;[exact H|exact B].
Qed.

Theorem setter_keeps_packet {F}(s t:state 64 F) ev tab keys nodes ord cap size stride b value ret:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord ev stride cap ->
owned_merge_log s ev (deletion_log_cells s tab ev) ->(forall l,gas_cell s ev 88=panSem.Word l ->w2n tab+88<=w2n l) ->
data_clear s ev tab stride ->mapped s ->frame_record ev ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t ev 136=panSem.Word tab /\deletion_ready t tab keys nodes ord cap size stride /\
owned_merge_log t ev (deletion_log_cells t tab ev) /\(forall l,gas_cell t ev 88=panSem.Word l ->w2n tab+88<=w2n l) /\
data_clear t ev tab stride.
Proof.
intros P136 R Order Own Lh Clear M Fr T K V Run.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(deletion_step s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(Rt & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(w2n_lt ev)as Evb.
change(w2n heap_limit)with scratchStart in *.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
{ intros a A;apply(deletion_step_keep s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
- change(w2n heap_limit)with scratchStart;lia.
- unfold table_apart,seg_apart;repeat split;right;lia. }
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(K88:gas_cell t ev 88=gas_cell s ev 88)by(unfold gas_cell;apply Keep;rewrite Off by lia;lia).
assert(K136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply Keep;rewrite Off by lia;lia).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(setter_keeps_frontier low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
pose proof(Lh l L88)as Tl.
assert(KL:forall i,i<=16 ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia).
assert(ClearT:data_clear t ev tab stride).
{ intros l' d' c' A88 A0 A16 Cb;rewrite K88 in A88;rewrite L88 in A88;injection A88 as <-.
rewrite KL in A0,A16 by lia.
destruct(Clear l d' c' L88 A0 A16 Cb)as(Sc & Hp);split;[exact Sc|].
intros Low i Ri;destruct(Hp Low i Ri)as(Al & Cl);split;[exact(Mono _ Al)|].
apply(deletion_step_arrays s t tab keys nodes ord b _ cap size stride value ret R M T K V Run);[|exact Cl].
rewrite w2n_n2w,N.mod_small;[exact Al|destruct Al as(h & _ & Hb & Hl);change(w2n heap_limit)with 2952790016 in Hl;change(dimword 64)with 18446744073709551616;lia]. }
destruct(ready_heap t tab keys nodes ord cap size stride Rt)as(hp2 & Hp2 & HpHi).
change(w2n heap_limit)with scratchStart in HpHi.
split;[unfold gas_cell in *;rewrite K136;exact P136|split;[exact Rt|split;[|split;[|exact ClearT]]]].
- exists l,data,count,c;split;[rewrite K88;exact L88|split;[unfold vector_words;rewrite !KL by lia;exact(conj V0(conj V8 V16))|]].
repeat(split;[assumption|]).
intros x Px Wx.
destruct Px as[->|[->|B]];[exact(Disj _ (or_introl eq_refl) Wx)|exact(Disj _ (or_intror(or_introl eq_refl)) Wx)|].
assert(Lx:w2n tab+88<=w2n x \/(w2n data<scratchStart /\w2n data<=w2n x<w2n data+8*c)).
{ destruct Wx as[(i & I & ->)|(Wl & Wh)].
- left;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- destruct(N.le_gt_cases scratchStart (w2n data))as[Sd|Hd].
+ left;pose proof(proj1(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia)) Sd);lia.
+ right;lia. }
destruct Lx as[Hi|(Hd & Lo & Hi)].
+ destruct(deletion_log_band t ev hp2 tab keys nodes ord cap size stride Hp2 Rt Order x B)as[H|H];lia.
+ set(i:=(w2n x-w2n data)/8).
assert(Ix:8*i<=w2n x-w2n data<8*i+8)by(unfold i;pose proof(N.div_mod(w2n x-w2n data)8 ltac:(lia));pose proof(N.mod_lt(w2n x-w2n data)8 ltac:(lia));lia).
assert(Ic:i<c)by(unfold i in *;lia).
destruct(proj2(ClearT l data c ltac:(rewrite K88;exact L88) ltac:(rewrite KL by lia;exact V0) ltac:(rewrite KL by lia;exact V16) ltac:(change(dimword 64)with 18446744073709551616;lia)) Hd i Ic)as((h & Hh & Hb) & Cl).
change(w2n heap_limit)with scratchStart in Hb.
assert(Aw:w2n(n2w(w2n data+8*i):word 64)=w2n data+8*i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct B as[Hdr|(ns & c2 & Small & N40 & C80 & Rlo & Rhi)].
* lia.
* apply(clear_not_node t tab keys nodes ord cap size stride _ x ns c2 Rt Cl ltac:(rewrite Aw;lia) Small N40 C80 Rlo Rhi).
- intros l' A;rewrite K88 in A;exact(Lh l' A).
Qed.
End Qz1b06.

Module Qz1b07.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.

Import Qz1b04 Qz1aec Qz1af0 Qz1ac6 Qz1ab6 Qz16e9.

Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz64 Qzd8.
Import Qz95b Qz1b05 Qz8c Qz17 Qz63 Qz3c.
Import Qz14c7 Qz162 Qz4b Qz46 Qz2a5 Qz11fa Qzd6c Qz9fd.
Import Qz1b06 Qz1adb Qz172.
Open Scope N_scope.
Local Opaque evaluate.

(* log_append moves the heap pointer past a grown buffer. *)
Theorem log_append_growth {F}(s t:state 64 F) ev l hp n cap rv:
mapped s ->has_word s(strlit "e")ev ->gas_cell s ev 88=panSem.Word l ->
gas_cell s l 8=panSem.Word(n2w n) ->gas_cell s l 16=panSem.Word(n2w cap) ->n<=cap ->16*cap<dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,heap_ptr_at t stop /\w2n hp+(if n<?cap then 0 else 16*cap)<=w2n stop<=w2n heap_limit.
Proof.
intros M E List Len K Fit Size H Limit Run.
pose proof(proj1 M:code s=guest_table)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 slot M H Limit
ltac:(change(dimword 64)with 18446744073709551616 in *;lia) Fit ltac:(change(dimword 64)with 18446744073709551616 in *;lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
exists(if n<?cap then hp else heap_next hp(n2w(8*cap*2)));split.
- unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(if n<?cap then hp else heap_next hp(n2w(8*cap*2))))).
rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact Frontier.
- destruct(n<?cap);lia.
Qed.

(* Any slot between the heap pointer and the scratch arena is clear of a ready table's current arrays. *)
Lemma fresh_slot_clear {F}(s:state 64 F) tab ok on oo oc size stride p hp a:
deletion_ready s tab ok on oo oc size stride ->scratch_table_order tab ok on oo p stride oc ->
heap_ptr_at s hp ->w2n hp<=w2n a ->w2n a+8<=scratchStart ->deletion_arrays_clear s tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(S1 & S2 & S3 & S4 & S5) Hp Lo Up k n o c Kc Nc' Oc Cc Small.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in Kc;rewrite(proj2 Ns)in Nc';rewrite(proj2 Os)in Oc.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in Cc.
injection Kc as <-;injection Nc' as <-;injection Oc as <-;injection Cc as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
subst c;unfold seg_apart.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h & H & Bound & _)].
- subst;lia.
- change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Theorem append_keeps_clear {F}(s t:state 64 F) ev tab keys nodes ord cap size stride entry cursor rv:
gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord ev stride cap ->owned_merge_log s ev (deletion_log_cells s tab ev) ->
data_clear s ev tab stride ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->data_clear t ev tab stride.
Proof.
intros P136 R Order Own Clear M Fr Hp Lim E Log Run.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(_ & Keep).
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I;unfold gas_cell;apply Keep;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Tr:forall a,deletion_arrays_clear s tab stride a ->deletion_arrays_clear t tab stride a).
{ intros a C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
destruct Own as(l & data & count & c & L88 & (V0 & V8 & V16) & Sl & Lp & Pos & Fit & Span & Disj).
assert(Size:16*c<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t ev entry l data cursor count c rv M Hp Lim ltac:(change(w2n heap_limit)with scratchStart;exact Sl) Pos Fit Span
ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log L88 (conj V0(conj V8 V16)) Run)as(Header & Count & End & Stored & Grew).
destruct(log_append_growth s t ev l cursor count c rv M E L88 V8 V16 Fit Size Hp Lim Run)as(stop & Hs & Gain).
intros l' d' c' A88 A0 A16 Cb.
assert(Ll:l'=l).
{ unfold gas_cell in A88;rewrite Keep in A88 by(left;reflexivity);change(gas_cell s ev 88=panSem.Word l')in A88;rewrite L88 in A88;injection A88 as <-;reflexivity. }
subst l'.
destruct Header as(H0 & H8 & H16).
rewrite H0 in A0;injection A0 as <-.
change(w2n heap_limit)with scratchStart in *.
destruct(count<?c)eqn:Room.
- assert(H16':gas_cell t l 16=panSem.Word(n2w c))by exact H16;rewrite H16' in A16.
assert(Ec:(n2w c:word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
destruct(Clear l data c L88 V0 V16 ltac:(change(dimword 64)with 18446744073709551616;lia))as(Sc & Hc);split;[exact Sc|].
intros Low i Ri;destruct(Hc Low i Ri)as(Al & Cl);exact(conj(Mono _ Al)(Tr _ Cl)).
- assert(H16':gas_cell t l 16=panSem.Word(n2w(2*c)))by exact H16;rewrite H16' in A16.
specialize(Grew eq_refl);change(w2n heap_limit)with scratchStart in Grew.
assert(Ec:(n2w(2*c):word 64)=n2w c')by congruence;apply(f_equal(@w2n 64))in Ec;rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c'.
split;[intros Bad;lia|intros _ i Ri].
split.
+ exists stop;split;[exact Hs|split;[lia|change(w2n heap_limit)with scratchStart;lia]].
+ apply Tr;apply(fresh_slot_clear s tab keys nodes ord cap size stride ev cursor _ R Order Hp);
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1b07.

Module Qz1b08.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f Qz40a Qz16e9.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz1ade Qz968 Qz965 Qz1afd Qz1adc Qz1ada Qz39b Qz10a8 Qz162.


Import Qz1b00 Qz1b02 Qz1b03 Qz13a3 Qz2e4.
Open Scope N_scope.
Local Opaque evaluate.

(* Companion over the suspended tail of the frame chain: every suspended pair carries its refund packet. *)



Lemma nested_records_above root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\frame_record p.
Proof.
intros N;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E.
induction N as[ev0 root Frame Gap|root stack parent prev tail0 child rec0 Old IH Frame Below Gap];intros ev rec tail E;
injection E as E1 E2 E3;subst;[intros p r[]|].
pose proof(nested_frame_geometry _ _ _ Old)as((Fp & Pg & _) & _).
intros p r [Eq|In];[injection Eq as <- <-;split;[exact Below|exact Fp]|].
destruct(IH parent prev tail0 eq_refl p r In)as(Hi & Fr);split;[lia|exact Fr].
Qed.

(* Transport: a step that keeps memory at and above the active frame's top, the heap cells the packets
   read below the heap pointer, memaddrs, and the heap floor keeps every tail packet. *)
End Qz1b08.

Module Qz1b09.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.

Import Qz1b04 Qz1aec Qz1af0 Qz1ac6 Qz1ab6 Qz16e9.

Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz64 Qzd8.
Import Qz95b Qz1b05 Qz8c Qz17 Qz63 Qz3c.
Import Qz14c7 Qz162 Qz4b Qz46 Qz2a5 Qz11fa Qzd6c Qz9fd.

Import Qz1b06 Qz1adb Qz172 Qz1b07 Qz1b08 Qz13a3 Qz1b02.
Open Scope N_scope.
Local Opaque evaluate.

(* The refund packet of a frame pair together with its log data clearance. *)
Definition full_packet {F}(s:state 64 F)(p r:word 64):=exists tab keys nodes ord cap size stride,
gas_cell s p 136=panSem.Word tab /\deletion_ready s tab keys nodes ord cap size stride /\
scratch_table_order tab keys nodes ord p stride cap /\owned_merge_log s p (deletion_log_cells s tab p) /\
w2n r+104<=w2n ord /\(forall l,gas_cell s p 88=panSem.Word l ->w2n tab+88<=w2n l) /\data_clear s p tab stride.

Lemma full_pair {F}(s:state 64 F) p r:full_packet s p r ->pair_packet s p r.
Proof. intros(tab & keys & nodes & ord & cap & size & stride & A & B & C & D & E & G & _);exists tab,keys,nodes,ord,cap,size,stride;auto 8. Qed.

Lemma clear_transfer {F}(s t:state 64 F) tab stride a:
(forall i,i<88 ->gas_cell t tab i=gas_cell s tab i) ->deletion_arrays_clear s tab stride a ->deletion_arrays_clear t tab stride a.
Proof. intros Hdr C k n o c K N O Cc Small;rewrite !Hdr in K,N,O,Cc by lia;exact(C k n o c K N O Cc Small). Qed.

Theorem full_packet_frame {F}(s t:state 64 F) p r:
full_packet s p r ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s p a ->memory t a=memory s a) ->full_packet t p r.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & (l & data & count & c & P88 & (V0 & V8 & V16) & Rest) & Rb & Lh & Clear) Dom Mono Keep.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(Del:forall a,deletion_log_cells s tab p a ->memory t a=memory s a)by(intros a A;apply Keep;left;exists tab;exact(conj P136 A)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Del;right;right;exact A).
assert(Hd:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i)by(intros i I;unfold gas_cell;apply Keep;right;exists l;split;[exact P88|exists i;split;[exact I|reflexivity]]).
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i)by(intros i I;unfold gas_cell;apply Bd;left;rewrite frame_slot_offset by lia;lia).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Del;left;reflexivity).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Del by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split]]]].
- exists l,data,count,c;split;[rewrite K88;exact P88|].
split;[unfold vector_words;rewrite !Hd by(cbn;auto);exact(conj V0(conj V8 V16))|].
destruct Rest as(Sl & Lp & Pos & Fit & Span & Disj).
repeat(split;[assumption|]).
intros x Px Wx;apply(Disj x);[apply(proj1(deletion_cells_transfer s t tab p Room Bd x));exact Px|exact Wx].
- intros l' L;rewrite K88 in L;exact(Lh l' L).
- intros l' d' c' A88 A0 A16 Cb;rewrite K88,P88 in A88;injection A88 as <-.
rewrite Hd in A0,A16 by(cbn;auto).
destruct(Clear l d' c' P88 A0 A16 Cb)as(Sc & Hc);split;[exact Sc|].
intros Lo i Ri;destruct(Hc Lo i Ri)as(Al & Cl);exact(conj(Mono _ Al)(clear_transfer s t tab stride _ Hdr Cl)).
Qed.

(* The active frame's direct writers: LOG appends and htab_set into its own table. *)
Theorem full_log_append {F}(s t:state 64 F) ev rec entry cursor rv:
full_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear) M Fr Hp Lim E Log Run.
pose proof(append_keeps_clear s t ev tab keys nodes ord cap size stride entry cursor rv P136 R Order Own Clear M Fr Hp Lim E Log Run)as ClearT.
set(P:=deletion_log_cells s tab ev).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(Own' & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t))
by(intros low A;exact(log_append_floor low s t _ M A Run I)).
assert(Bd:forall a,bounded_deletion_cell s tab a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;exact A).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ev);lia).
exists tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact(bounded_deletion_frame s t tab keys nodes ord cap size stride R Dom Mono Bd)|split;[exact Order|split;[|split;[exact Rb|split;[|exact ClearT]]]]].
- apply(owned_footprint_iff t ev P);[|exact Own'].
intros a A;exact(proj1(deletion_cells_transfer s t tab ev Room Bd a)A).
- intros l L;apply Lh;unfold gas_cell in L|-*;rewrite Keep in L by(left;reflexivity);exact L.
Qed.

Theorem full_table_set {F}(s t:state 64 F) ev rec b value ret:
full_packet s ev rec ->mapped s ->frame_record ev ->has_word s(strlit "t")(load_table(memory s)ev 136) ->
has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->full_packet t ev rec.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Clear) M Fr T K V Run.
assert(Tt:has_word s(strlit "t")tab)by(unfold load_table in T;change(theWord(gas_cell s ev 136))with(load_table(memory s)ev 136)in T;unfold load_table in T;change(memory s(ev+n2w 136)%w)with(gas_cell s ev 136)in T;rewrite P136 in T;exact T).
destruct(setter_keeps_packet s t ev tab keys nodes ord cap size stride b value ret P136 R Order Own Lh Clear M Fr Tt K V Run)
as(P' & R' & Own' & Lh' & Clear').
exists tab,keys,nodes,ord,cap,size,stride;auto 8.
Qed.

(* Seed at the reached frame_open of the actual program. *)
Local Transparent guest_table.
Theorem installed_full_packet input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->empty_word t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\handler_frame_cells child /\
(w2n child<=scratchEnd ->full_packet t child rec).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]).
assert(Prev:continuation_word s)by(apply(installed_frame_words input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D At ltac:(cbn;auto))as(parent & Ev).
destruct(installed_pair_packet input ctxt s0 k s t kind msg ret D At Kind Msg Run Arena Empty)as(child & rec & -> & Cur & Cells & Pk).
destruct(frame_open_log_table s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
destruct(frame_open_publishes_logs s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
destruct Below as(sp' & Fp' & Sp' & Le);change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Fp';rewrite Fp in Fp';injection Fp' as <-.
exists child,rec;split;[reflexivity|split;[exact Cur|split;[exact Cells|]]].
intros Hi;destruct(Pk Hi)as(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh).
rewrite P136 in L136;injection L136 as <-.
exists tab,keys,nodes,ord,cap,size,stride;split;[exact P136|split;[exact R|split;[exact Order|split;[exact Own|split;[exact Rb|split;[exact Lh|]]]]]].
intros l2 d2 c2 A88 A0 A16 Cb;rewrite G88 in A88;injection A88 as <-;rewrite G0 in A0;injection A0 as <-.
split;[intros _;exact Ord|intros Bad;lia].
Qed.

(* Tail companion with full packets. *)
Definition tail_full {F}(s:state 64 F)(tail:list(word 64*word 64)):=forall p r,List.In(p,r)tail ->full_packet s p r.

Theorem tail_full_frame {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r a,List.In(p,r)tail ->owned_packet_cell s p a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
tail_full t tail.
Proof.
intros N Pk Hp Dom Mono High Heap p r In.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
apply(full_packet_frame s t p r (Pk p r In) Dom Mono).
intros a A;destruct(pair_cells_above s p r hp (full_pair s p r (Pk p r In)) Hp Fr a A)as[H|H].
- exact(Heap p r a In A H).
- apply High;lia.
Qed.

(* Push: the active pair joins the tail; pop: the head leaves it. *)
Lemma tail_full_push {F}(s:state 64 F) ev rec tail:full_packet s ev rec ->tail_full s tail ->tail_full s((ev,rec)::tail).
Proof. intros A T p r [E|In];[injection E as <- <-;exact A|exact(T p r In)]. Qed.
End Qz1b09.

Module Qz1b0a.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.

Import Qz1b04 Qz1aec Qz1af0 Qz1ac6 Qz1ab6 Qz16e9.

Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz64 Qzd8.
Import Qz95b Qz1b05 Qz8c Qz17 Qz63 Qz3c.
Import Qz14c7 Qz162 Qz4b Qz46 Qz2a5 Qz11fa Qzd6c Qz9fd.

Import Qz1b06 Qz1adb Qz172 Qz1b07 Qz1b08 Qz13a3 Qz1b02.

Import Qz1b09 Qz67b.
Open Scope N_scope.
Local Opaque evaluate.

(* A frame's relocated deletion arrays (keys..order, contiguous in the heap) as one reserved segment. *)
Definition relocated_segment {F}(s:state 64 F)(p b:word 64)(len:N):=exists tab keys nodes ord cap,
gas_cell s p 136=panSem.Word tab /\gas_cell s tab 32=panSem.Word keys /\gas_cell s tab 40=panSem.Word nodes /\
gas_cell s tab 48=panSem.Word ord /\gas_cell s tab 80=panSem.Word(n2w cap) /\cap<134217728 /\w2n nodes<scratchStart /\
b=keys /\w2n keys+len=w2n ord+(cap+1)*8.

(* Every heap cell a packet reads lies inside its relocated segment. *)
Theorem packet_heap_reserved {F}(s:state 64 F) p r hp a:
pair_packet s p r ->frame_record p ->heap_ptr_at s hp ->owned_packet_cell s p a ->w2n a+8<=w2n hp ->
exists b len,relocated_segment s p b len /\contained_word b len a.
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A Below.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Order as(S1 & S2 & S3 & S4 & S5).
pose proof(ready_heap s tab ok on oo oc size stride R)as(h & Hh & HhLim).
unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
change(w2n heap_limit)with scratchStart in *.
pose proof(w2n_lt p)as Pb.
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|[Hdr|(ns & c & Small & V & C & Lo & Up)]]].
+ exfalso;assert(w2n(p+n2w 88)%w=w2n p+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;assert(w2n(p+n2w 136)%w=w2n p+136)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia);lia.
+ exfalso;lia.
+ pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
rewrite(proj2 Ns)in V;injection V as <-;subst c.
destruct Place as[(Ek & En & Eo & Ec & _ & _)|(Sk & KE & NO & h2 & H2 & Bound & _)].
* exfalso;subst;lia.
* unfold heap_ptr_at in Hp;rewrite Hp in H2;injection H2 as <-.
exists keys,(w2n ord+(cap+1)*8-w2n keys);split.
-- exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[lia|split;[reflexivity|lia]]]]]]]].
-- unfold contained_word;lia.
- exfalso;destruct Own as(l' & data & count & c & L' & _ & Sl & Lp & _).
rewrite L in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

(* Tail transport with the heap premise stated over reserved segments. *)
Theorem tail_full_reserved {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
tail_full t tail.
Proof.
intros N Pk Hp Dom Mono High Seg.
apply(tail_full_frame s t root stack ev rec tail hp N Pk Hp Dom Mono High).
intros p r a In A Below.
destruct(nested_records_above _ _ _ _ _ N p r In)as(_ & Fr).
destruct(packet_heap_reserved s p r hp a (full_pair s p r (Pk p r In)) Fr Hp A Below)as(b & len & Rs & Cw).
exact(Seg p r b len In Rs a Cw).
Qed.
End Qz1b0a.

Module Qz1b0b.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af1 Qz1ac6 Qz40a Qz17.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Import Qze5.
Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qz2a5 ProtectedGlobal Qz966 Qz967 Qz6d1 Qz965 Qz2af.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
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
Import Qz2c2 Qz2bf Qz2bb.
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
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz150 Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1ab4 Qz1aea Qz843.

Import Qz1af7 Qz1aff Qz968 Qz965 Qz1ada Qz39b Qz10a8.



Import Qz1b00 Qz1b03 Qz1afc Qz1ade Qz1afd Qz1af6 Qz1adc.
Import Qz72 Qz356 Qz40a Qz357 Qz657.

Import Qz1b04 Qz1ac6 Qz1ab6 Qz16e9.

Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz64 Qzd8.
Import Qz95b Qz1b05 Qz8c Qz17 Qz63 Qz3c.
Import Qz14c7 Qz162 Qz4b Qz46 Qz2a5.

Import Qz1b06 Qz1adb Qz172 Qz1b07 Qz1b08 Qz13a3 Qz1b02.


Import Qz1b09 Qz67b.
Import Qzefd Qz9fd Qz9fc Qz67d.

Import Qz19b7 Qzf76 Qz1aef Qz1aec Qz11fa Qz6b5 Qzd6b Qzeb7 Qzc30 Qz889 Qzf0b Qzd6c.

Import Qz1b0a Qz1af0 Qzdea.
Open Scope N_scope.
Local Opaque evaluate.

(* Clearance of the lookup layout from a frame's deletion arrays, pointwise: relocated arrays are a reserved
   segment (in owns, allocated after the message tables), original arrays lie in scratch. *)
Theorem layout_clear {F}(s:state 64 F)(bs tx msg fence first hp:word 64) rows owns (p tab ok on oo:word 64) oc size stride:
reusable_instance_group s hp owns rows ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->
gas_cell s p 136=panSem.Word tab ->deletion_ready s tab ok on oo oc size stride ->scratch_table_order tab ok on oo p stride oc ->
(forall b len,relocated_segment s p b len ->owns b len /\w2n msg+176<=w2n b) ->
forall a,lookup_layout_cell bs tx msg rows a ->allocated_through(w2n a+8)(globals s) /\deletion_arrays_clear s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n heap_limit)with scratchStart in Lim.
apply(initial_deletion_arrays s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as <-.
destruct Place as[(Ek & En & Eo & Ec & Hl & _)|(Sk & KE & NO & h & H & Bound & _)].
- exfalso;change(w2n heap_limit)with scratchStart in Hl;lia.
- assert(Seg0:relocated_segment s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own & Mlow).
destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold contained_word in *;unfold seg_apart.
+ lia.
+ lia.
+ lia.
+ pose proof(proj2(proj1 Gr r I) keys _ b len Own Seg)as Ap;unfold segment_apart in Ap;lia.
Qed.


(* The active frame's own-table htab_set keeps the runtime tables once its relocated arrays are reserved. *)
End Qz1b0b.

Module Qz1b0c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd6c Qzdea Qzf0b Qz9fd Qz67b Qz9f7 Qz11fa Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz162 Qz4b Qz6b0 Qz183 Qzc2d Qz13e7.
Open Scope N_scope.

Theorem reserved_tables_across_fresh_region {F}(s t:state 64 F)bs tx msg fence first hp stop owns (after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:reusable_instance_group s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold segment_apart;right;lia. }
apply(runtime_group_data_frame s t hp stop _ _ Owned (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1b0c.

Module Qz1b0d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd6c Qzdea Qzf0b Qz9fd Qz67b Qz9f7 Qz11fa Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz162 Qz4b Qz6b0 Qz183 Qzc2d Qz13e7.
Open Scope N_scope.

Import Qz1b0c Qz6b5 Qzd6b Qzeb7 Qzc30 Qz889 Qzf0b Qzd6c Qz11fa.
(* reserved_tables_across_fresh_region with only the lookup layout cells preserved (writers that also update
   their own reserved segment, e.g. a growing frame deletion table). *)
Theorem reserved_tables_across_fresh_layout {F}(s t:state 64 F)bs tx msg fence first hp stop owns (after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:reusable_instance_group s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold segment_apart;right;lia. }
apply(runtime_group_data_frame s t hp stop _ _ Owned (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1b0d.

Module Qz1b0e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.

Import Qz150.
Import Qz579 Qz578 Qz535 Qz159.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz1ac3 Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz1ab6 Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz17 Qz1ac1 Qz15a Qz157.
Import Parameters SourceSemantics.
Import Qz17b Qz15e Qz644 Qz181 Qz17c Qz1b Qz989.

Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.

Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.

Import Qz1ac6 Qz1aeb.
Import Qz1aec Qz1aef.
Import Qz1af0 Qz1ac5.
Open Scope N_scope.
Local Opaque evaluate.

(* htab_set on a ready deletion table either keeps the array header (keys, nodes, order, capacity) or
   grows into fresh arrays between the old and new heap pointers. *)
Theorem deletion_step_segment {F}(s t:state 64 F)(tab okeys onodes oord b:word 64) ocap size stride value ret hp:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->heap_ptr_at s hp ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i) \/
exists ns os stop cap,2<=cap /\cap<134217728 /\gas_cell s tab 80=panSem.Word(n2w cap) /\grown_arrays t tab hp ns os stop cap stride /\
gas_cell t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M Hp T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',linked_post t tab keys nodes ord pos' next' root' size stride cap live' tag' ->
forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
destruct Post' as(_ & Head' & (_ & _ & _ & _ & _ & _ & _ & _ & Ks' & Ns' & _ & Os') & _).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & _)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
pose proof Post as(O & Head & Lay & Rs).
destruct Floor as(h & Hpg & Lo & Up).
unfold heap_ptr_at in Hp;rewrite Hp in Hpg;injection Hpg as <-.
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Post'|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Same _ _ _ _ _ Post').
+ right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_ & Head' & _).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.

Import Qz1b0b Qz1b0d Qzf76 Qz1b0a Qz6b5 Qzd6b Qzeb7 Qzc30 Qz889 Qzf0b Qzd6c Qz11fa Qz1ab6.

(* The active frame's own-table htab_set keeps the runtime tables with the reservation updated to the
   frame's current relocated segment (unchanged, or freshly grown). *)
Theorem active_set_reserve {F}(s t:state 64 F) bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:
runtime_tables_owning s bs tx msg fence first owns ->frame_record p ->gas_cell s p 136=panSem.Word tab ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord p stride cap ->
(forall b len,relocated_segment s p b len ->owns b len /\w2n msg+176<=w2n b) ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
let after:=fun b len=>owns b len \/relocated_segment t p b len in
runtime_tables_owning t bs tx msg fence first after /\
(forall b len,relocated_segment t p b len ->after b len /\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp & _ & _ & _ & H & Ah & Hi & B1 & B2 & B3 & B4 & B5 & _).
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(G & stop & Hs & As & Span).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(K136:gas_cell t p 136=gas_cell s p 136).
{ unfold gas_cell;apply(deletion_step_keep s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold table_apart,seg_apart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(deletion_step_segment s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,relocated_segment t p b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) /\
(forall b len,relocated_segment t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len (tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len);
rewrite K136,P136 in Q136;injection Q136 as <-;
(destruct Cls as[Same|(ns & os & st & c0 & C2 & Cb0 & C80s & Arr & C80t)];
[assert(Rs:relocated_segment s p k len)by(exists tab,k,n,o,c;rewrite <-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow & Ml)|]).
- left;exact Ow.
- destruct Arr as(A32 & A40 & A48 & L1 & L2 & L3 & L4 & _ & _ & _ & Hst).
change(gas_cell t tab 32=panSem.Word hp)in A32;change(gas_cell t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;
rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
unfold heap_ptr_at in Hst,Hs;rewrite Hs in Hst;injection Hst as <-.
right;lia.
- exact Ml.
- destruct Arr as(A32 & _).
change(gas_cell t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover & Msg).
split.
- apply(reserved_tables_across_fresh_layout s t bs tx msg fence first hp stop owns after);
[intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span
|exact(G (strlit "bs")(or_introl eq_refl))|exact(G (strlit "ts")(or_intror(or_introl eq_refl)))
|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(layout_clear s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al & Cl).
exact(deletion_step_low s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End Qz1b0e.

Module Qz1b0f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.

Import Qz150.
Import Qz579 Qz578 Qz535 Qz159.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz1ac3 Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz1ab6 Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz17 Qz1ac1 Qz15a Qz157.
Import Parameters SourceSemantics.
Import Qz17b Qz15e Qz644 Qz181 Qz17c Qz1b Qz989.

Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.

Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.

Import Qz1ac6 Qz1aeb.
Import Qz1aec Qz1aef.

Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz1b0a Qz1b09 Qz1b03 Qz1b08 Qz13a3 Qz67b Qz657 Qz1ab6.
Open Scope N_scope.
Local Opaque evaluate.

(* Words of a frame's relocated segment are allocated. *)
Lemma reserved_allocated {F}(s:state 64 F) p r b len a:
pair_packet s p r ->relocated_segment s p b len ->contained_word b len a ->allocated_through(w2n a+8)(globals s).
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & _)(tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len) (Lo & Hi).
rewrite P136 in Q136;injection Q136 as <-.
destruct R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & _ & _ & _ & _ & _ & _ & Cb' & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ns)in N40;injection N40 as <-;rewrite(proj2 Os)in O48;injection O48 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
destruct Place as[(_ & _ & _ & _ & Hl & _)|(_ & _ & _ & h & H & Bound & Top)].
- exfalso;change(w2n heap_limit)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.

(* The active frame's own-table htab_set (growing or not) keeps every suspended frame's packet, given that the
   suspended frames' relocated segments are clear of the active table's arrays. *)
Theorem active_set_keeps_tail {F}(s t:state 64 F) root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord ev stride cap ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->tail_full t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(deletion_step s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_ & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(tail_full_reserved s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(setter_keeps_frontier low s t _ M A Run I).
- intros a A;apply(deletion_step_keep s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+ destruct(nested_frame_geometry _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n heap_limit)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+ unfold table_apart,seg_apart;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(deletion_step_low s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(reserved_allocated s p r b0 len a (full_pair s p r(Pk p r In)) Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

(* The separation premise survives the same step (also across growth of the active arrays). *)
Theorem active_set_keeps_sep {F}(s t:state 64 F) root stack ev rec tail tab keys nodes ord cap size stride b value ret:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord ev stride cap ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall p r b0 len,List.In(p,r)tail ->relocated_segment t p b0 len ->forall a,contained_word b0 len a ->deletion_arrays_clear t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof(full_pair s p r(Pk p r In))as(tab' & ok & on & oo & oc & size' & stride' & P136 & R' & Order' & _ & Rb & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(nested_frame_geometry _ _ _ N)as((Fe0 & Gap0 & _) & _).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(deletion_step_keep s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(nested_frame_geometry _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n heap_limit)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
unfold table_apart,seg_apart;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b0 len).
{ destruct Rt as(tb & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as <-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;
rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(deletion_step_arrays s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(reserved_allocated s p r b0 len a (full_pair s p r(Pk p r In)) Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

Import Qz65e Qz660 Qz1aec Qz1b06 Qz843.
(* The union loop into the active frame's own deletion table keeps every suspended packet and the separation. *)



(* The union loop into the active frame's own table keeps its own full packet. *)
Theorem union_keeps_active {F}(s t:state 64 F) ev rec tab rv:
mapped s ->frame_record ev ->has_word s(strlit "dst")tab ->gas_cell s ev 136=panSem.Word tab ->full_packet s ev rec ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>full_packet st ev rec /\gas_cell st ev 136=panSem.Word tab).
enough(H:P(state_frame t))by exact(proj1 H).
refine(union_iteration_return s P (proj1 M) _ t rv Run (conj Pk P136)).
intros entry finish v At Set_ (Pe & Q136).
destruct(union_setter_arguments s entry tab(proj1 M) Dst At)as(caller & key & val & _ & T & K & V & _).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:has_word entry(strlit "t")(load_table(memory entry)ev 136)).
{ unfold load_table;change(memory entry(ev+n2w 136)%w)with(gas_cell(state_frame entry)ev 136);rewrite Q136;exact T. }
pose proof(full_table_set entry finish ev rec key(Word val) v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' & _ & _ & _ & _ & _ & _ & P' & _).
destruct Pe as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P0 & R0 & O0 & _).
change(gas_cell entry ev 136=panSem.Word tab)in Q136;change(gas_cell entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(deletion_step entry finish tab _ _ _ key _ _ _ (Word val) v R0 Me T K V Set_)as(_ & _).
pose proof O0 as(_ & _ & _ & _ & Top).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(deletion_step_keep entry finish tab _ _ _ key _ _ _ _ (Word val) v R0 Me T K V Set_);[exact Q136| |].
- change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1 & L2 & L3 & L4 & L5);lia.
- unfold table_apart,seg_apart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_ & A1 & A2 & A3 & A4);repeat split;right;lia.
Qed.
End Qz1b0f.

Module Qz1b10.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.

Import Qz150.
Import Qz579 Qz578 Qz535 Qz159.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz1ac3 Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz1ab6 Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz17 Qz1ac1 Qz15a Qz157.
Import Parameters SourceSemantics.
Import Qz17b Qz15e Qz644 Qz181 Qz17c Qz1b Qz989.

Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.

Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.

Import Qz1ac6 Qz1aeb.
Import Qz1aec Qz1aef.

Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz1b0a Qz1b09 Qz1b03 Qz1b08 Qz13a3 Qz67b Qz657 Qz1ab6.

Import Qz1b0f Qz2e3 Qz2cd Qz1b00 Qz1afd Qz1af6.
Open Scope N_scope.
Local Opaque evaluate.

Lemma ready_stride {F}(s:state 64 F) tab ok on oo oc size stride:
deletion_ready s tab ok on oo oc size stride ->gas_cell s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & _) & _ & _ & _ & _ & _ & _ & _ & Sb & _).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.

(* Separation of the suspended frames' relocated segments from the active table's current arrays. *)
Definition active_sep {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,
gas_cell s ev 136=panSem.Word tab ->gas_cell s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->
forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a.

Definition packet_state {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=full_packet s ev rec /\tail_full s tail /\active_sep s ev tail.



Lemma sep_instance {F}(s:state 64 F) ev tail tab keys nodes ord cap size stride:
active_sep s ev tail ->gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a.
Proof. intros Sep P136 R;destruct(ready_stride s tab keys nodes ord cap size stride R)as(S8 & Sb);exact(Sep tab stride P136 S8 Sb). Qed.

(* Generic step: memory from the active record up, the live relocated segments, memaddrs and the heap floor. *)
Theorem packet_state_frame {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n rec+104<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
packet_state t ev rec tail.
Proof.
intros N (Act & Tl & Sep) Hp Dom Mono High Seg.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
split;[|split].
- apply(full_packet_frame s t ev rec Act Dom Mono).
intros a A;destruct(pair_cells_above s ev rec hp(full_pair s ev rec Act)Hp Fe a A)as[H|H].
+ destruct(packet_heap_reserved s ev rec hp a(full_pair s ev rec Act)Fe Hp A H)as(b & len & Rs & Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+ exact(High a H).
- apply(tail_full_reserved s t root stack ev rec tail hp N Tl Hp Dom Mono).
+ intros a A;apply High;lia.
+ intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i)
by(intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(full_pair s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(clear_transfer s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

(* Precise version: only the active packet's own cells, memory above the active frame, and the suspended
   frames' relocated segments must be kept (active record and operand bank writes are allowed). *)
Theorem packet_state_precise {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
packet_state t ev rec tail.
Proof.
intros N (Act & Tl & Sep) Hp Dom Mono Own High Seg.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
split;[exact(full_packet_frame s t ev rec Act Dom Mono Own)|split].
- exact(tail_full_reserved s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i).
{ intros i I;unfold gas_cell;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(full_pair s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(clear_transfer s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

Import Qz1afd Qz1b06 Qz1b03.
(* The active operand bank [base,base+32cap) (above the log header, or below the frame's record) misses every
   cell of the active packet. *)
Theorem bank_misses_packet {F}(s:state 64 F)(ev rec base:word 64) cap (hp:word 64):
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->
forall a,owned_packet_cell s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp Lo Hi Place a A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+ left;lia.
+ destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import Qz13ea Qz4eb Qz13ce Qzef9 Qzedb Qz1219.
(* One placed bank write: stack_swap_positions keeps the whole packet state, given the bank lies above the
   log header or below the frame's record. *)
Theorem swap_keeps_packet {F}(s t:state 64 F) root stack ev rec tail i j sp hp rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
has_word s(strlit "i")i ->has_word s(strlit "j")j ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
executing_stack_state s ev rec ->
(forall base cap,gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->packet_state t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Place Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold allocated_through in *;rewrite G;exact A.
- intros a A;apply Keep;unfold outside_interval.
destruct(bank_misses_packet s ev rec b(w2n c)hp(full_pair s ev rec Act)Fe Hp Floor Fit (Place b c B C) a A)as[X|X];lia.
- intros a A;apply Keep;unfold outside_interval;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold outside_interval.
destruct(reserved_allocated s p r b0 len a(full_pair s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n heap_limit)with scratchStart in Hi2;left;lia.
Qed.
End Qz1b10.

Module Qz1b11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz1af3 Qz965 Qz2b2 Qzd90 Qz964 Qz963 Qz2ae Qz2a5 Qz966 Qz4ab Qz1aea Qz10a8 Qz843.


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
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2a9 Qz2ab.

Import Qz17 Qz2e7 Qz2b2 Qz2af Qz4fc Qz4fe Qz4ff Qz2ac.
Import Qz1af5 Qz500.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The log list allocated by after_bitmap lies below the incoming scratch pointer. *)
Theorem after_bitmap_log_below {F}(s t:state 64 F) fp sp e msg rv:
mapped s ->FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(new_frame_log_list en z fp sp ret (proj1 M) eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:has_word entry(strlit "e")e /\has_word entry(strlit "logs")l /\has_word entry(strlit "msg")msg)by
(unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs & Mge).
destruct(stored_word entry u _ (Var Local(strlit "logs")) _ _ (increment_eval entry _ e (n2w 88) Base) Logs Store)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Gl).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor (N.le_refl _))))).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(log_header_survives_suffix u last fp data e (e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)).
exact Pub.
Qed.

(* after_header: the log header lies below the incoming scratch pointer (the bitmap comes first). *)
Theorem after_header_log_below {F}(s t:state 64 F) e msg fp sp ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Eu:has_word u (strlit "e")e) by(unfold has_word;rewrite Lu;exact En).
assert(Mu:has_word u (strlit "msg")msg) by(unfold has_word;rewrite Lu;exact Mn).
assert(MapU:mapped u) by(exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)frame_key=Some(ValWord fp)).
{ rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(after_bitmap_log_below u last fp bm e msg ret MapU Fu Su Low ltac:(lia) Eu Mu Room End)as(l & Pl & Hl).
exists l;split;[exact Pl|lia].
Qed.


Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2e6 Qz2e8 Qz2b2.
Import Qz2e9.
Import Qz29c Qz29b Qz500 Qz4fc.
Import Qz501 Qz4fd.
(* frame constructor tail: the operand bank lies above the frame log header. *)
Theorem initialized_stack_above_logs {F} (s t:state 64 F) e msg sm fm ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\gas_cell t e 8=panSem.Word base /\gas_cell t e 16=panSem.Word(n2w 0) /\gas_cell t e 232=panSem.Word(n2w 32) /\gas_cell t e 128=panSem.Word(n2w 0) /\
exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_operand_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as (f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi)) in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p) in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as [v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;exact V0. }
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:gas_cell w e 16=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:gas_cell w e 128=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(returned_operand_fields_kept _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End) as [FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(after_header_log_below u last e msg lowF stack ret (MapU Mw) Eu Mu Fptr Sptr Ord Bound Bounds End)as(l & L88 & Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0) /\
exists l,gas_cell last e 88=panSem.Word l /\w2n l+24<=w2n stack).
cut(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold operand_offset;auto).
repeat split;[unfold gas_cell;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.


Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2ea Qz2b2.
Import Qz501 Qz4ab.
Import Qz502.
(* frame_new: the operand bank lies above the frame log header. *)
Theorem frame_new_stack_above_logs {F} (s t:state 64 F) msg ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0) /\
exists l,gas_cell t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map) as C.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(read_constructor_mark _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(read_constructor_mark mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set (e:=scratch_base (n2w 280) sp) in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry) by(exact(mapped_backward _ _ _ _ Rest (mapped_preserved _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as [w W];exists w;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;exact W. }
assert(Cells:handler_frame_cells e).
{ apply constructor_cells.
- exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) entry last'' e ret Ma De Rest).
- exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) entry last'' e ret Ma De Rest). }
destruct(initialized_stack_above_logs entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al (proj1 Cells) Rest) as (base & Limit & FinalArena & Slot & Height & Cap & Output & Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e /\w2n e+280<=dimword 64 /\w2n fp<=w2n e /\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\
w2n base+1024<=w2n e /\child_arena last'' base /\gas_cell last'' e 8=panSem.Word base /\gas_cell last'' e 16=panSem.Word(n2w 0) /\gas_cell last'' e 232=panSem.Word(n2w 32) /\gas_cell last'' e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption || reflexivity.
Qed.

Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2ea Qz2b2.
Import Qz2a6 Qz2b4 Qz2b3 Qz2a5.
Import Qz2eb Qz150.
Import Qz502 Qz503.
Import Qz504.

(* frame_open: the operand bank (+8) lies above the log header (+88) and below the frame record. *)
Theorem frame_open_stack_above_logs {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base l,ret=ValWord child /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base /\
w2n base+1024<=w2n child /\gas_cell t child 8=panSem.Word base /\gas_cell t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct(frame_new_stack_above_logs entry u msg val Map Empty eq_refl New) as (fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output & (l & L88 & Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_below v z child parent kind msg base ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as ((ptr & Cur & Below & NewArena) & Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite frame_slot_offset by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz1b11.

Module Qz1b12.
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

Import Qz13c9.

(* The active operand bank lies above the frame's log header l, or below its continuation record. *)
Definition bank_placement {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.

Lemma push_keeps_placement {F}(s t:state 64 F)child rec l r:
mapped s ->frame_record child ->active_child s child ->placed_stack s child ->bank_excludes_record s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
bank_placement s child rec l ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->bank_placement t child rec l.
Proof.
intros M Fc Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart) Width Place Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as <-;rewrite Ct in Cc;injection Cc as <-;exact(Place base cap B C).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as <-;rewrite Cn in Cc;injection Cc as <-;rewrite Sz;right;lia.
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.

Import Qz1b11.
Theorem frame_open_placement {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec l,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t child 88=panSem.Word l /\bank_placement t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(frame_open_stack_above_logs s t parent kind msg ret M Em Ev Cont K Msg E)as(child & rec & base & l & R & Cur & _ & _ & B8 & L88 & Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as <-;left;exact Lb.
Qed.
End Qz1b12.

Module Qz1b13.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f2 Qz4ed Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qz1218 Qzef7.
Import Qzede Qzf61.
Import Qzfae Qz13c8 Qz13be Qz13bf.


Import Qz13c9 Qz1b12 Qz1b10 Qz1b0f Qz1b0a Qz1b09 Qz1b03 Qz1b08 Qz13a3 Qz1b00 Qz67b Qzed3 Qzeda Qzf20 Qzed9 Qz40a Qz162 Qz4b Qz2a5 Qz1afd Qz1b06 Qz4eb Qz13ce Qzef9 Qzedb Qz1219 Qz4f8 Qz4f4 Qzf21 Qz45b.

Lemma active_cell_classify {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\forall i,List.In i [8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i [8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.






(* stack_push keeps the packet state: room (one slot of the bank and ev+16), growth (scratch below the old
   cursor, which is below the record), caught exception (no change). *)



Import Qz1a8 Qz4fa Qzd8a.
(* stack_pop writes only ev+16 (or nothing on exception). *)



Import Qzed0 Qz2da Qz13d2.
Lemma cell_handler_outside {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->scratchStart<=w2n rec ->owned_packet_cell s ev a ->handler_outside ev rec a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp Rlow A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev)) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ apply Gen;destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

(* The caught exception handler keeps the packet state. *)
Theorem exception_keeps_packet {F}(s t:state 64 F) root stack ev rec tail hp err rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->packet_state t ev rec tail.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
destruct(exception_frame_keys s t ev rec err rv [strlit "heap_ptr"] ltac:(vm_compute;reflexivity) M Em Ev Cur Fe Gap Err Run)as(Keys & Keep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _ (or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(cell_handler_outside s ev rec hp a(full_pair s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb;lia.
Qed.
End Qz1b13.

Module Qz1b14.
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
Import Qz2db Qz2ce Qz13a3 Qz4ea Qz2cd Qz2cb Qz2e4.

Import Qz4f1 Qz13cc Qz13cb Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bank_apart {F}(s:state 64 F)(ev a:word 64):=forall base cap,
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition kept_class(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\
forall i,List.In i [0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.

(* Every stack writer keeps a classified cell apart from the operand bank, and keeps it apart. *)
Lemma packet_stack_writer {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=value) site f args.
Proof.
intros M Fr Gap (Lev & Away) site f args Check Here x p ls rt o z At (Words & Ba & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j [8;232] ->forall i,List.In i [0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);
destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->bank_apart y ev a).
{ intros y K8 K232 base cap B C;unfold gas_cell in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(frame_slots_separate p en ev _ _ addr (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot Ap)as Safe.
exact(run_memory_cell p en addr (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body). }
split.
+ apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+ apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4e9.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto) 16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto) 16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
destruct Bank as(base' & cap' & top' & B' & C' & Hp' & Below & Apart).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hp in Hp';injection Hp' as <-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* destruct(room_push_bank_fields en z ev base sp cap fp top rv Mx Fr Ex B S C Room (proj2 Limit) Low Fit Hp Lo Floor Ordered Top Width Body)as(_ & Bt & Ct).
pose proof(returning_stack_push_frame en z ev base cap sp rv Mx Fr Ex B S C Room (proj2 Limit) ltac:(change(dimword 64)with 18446744073709551616;lia) Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as <-;rewrite Ct in Cz;injection Cz as <-;exact Bb.
-- apply Keep;[unfold outside_interval;lia|apply Away;cbn;auto].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(grown_push_above_and_fields en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as(Above & New).
pose proof(returning_grown_push_heap en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as Heap.
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
split.
++ intros b c Bz Cz;rewrite Bn in Bz;injection Bz as <-;rewrite Cn in Cz;injection Cz as <-.
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++ destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(full_stack_exit en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(caught_stack_push en z ev sp cap ex Mx Fr Ex S C Size (proj2 Limit) Body)as(_ & _ & Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.

Theorem stack_phrase_kept {F}stmt(s t:state 64 F)ev rec fuel r a:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->bank_apart s ev a ->kept_class ev rec a ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13c7.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(packet_stack_writer stmt s ev rec a (memory s a) M Fr Gap Cls) M fuel) M stmt Check s r t (reached_root _ _) (conj Live(conj Ba eq_refl)) Run Flow))).
Qed.

Import Qz1b10 Qz1b13 Qz1b12 Qz1b09 Qz1b03 Qz1b0a Qz1b0f Qz1b00 Qz13a3 Qz13e9 Qz13e8 Qze5f Qzed8 Qz1afd Qz1b06.

Lemma active_cell_shape {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

(* A checked stack phrase keeps the packet state. *)
Theorem stack_phrase_packet {F}stmt(s t:state 64 F) root stack ev rec tail l hp fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
executing_stack_words s ev rec ->gas_cell s ev 88=panSem.Word l ->bank_placement s ev rec l ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->packet_state t ev rec tail.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
pose proof Live as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fe(proj1 Live) Run Flow)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart s ev a ->memory t a=memory s a)
by(intros a K A;exact(stack_phrase_kept stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr") ltac:(cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(bank_misses_packet s ev rec base(w2n cap)hp(full_pair s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.

(* Bank placement and the log header handle survive every stack writer and hence checked stack phrases. *)
Lemma placement_stack_writer {F} stmt (s:state 64 F) ev rec l:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l) site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At (Words & Pl & L88) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j [8;88;232] ->forall i,List.In i [0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;
destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j [8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->
bank_placement y ev rec l /\gas_cell y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold gas_cell;rewrite K by(cbn;auto);exact L88]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
apply Transfer;intros j J.
pose proof(frame_slots_separate p en ev _ _ (ev+n2w j)%w (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(run_memory_cell p en _ (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4e9.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+ pose proof(f_equal fst(pop_exception_memory en z tag ex (proj1 Mx) Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(push_keeps_placement en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* pose proof(returning_stack_push_frame en z ev base cap sp rv Mx Fr Ex B S C Room (proj2 Limit) ltac:(change(dimword 64)with 18446744073709551616;lia) Width Body)as Keep.
unfold gas_cell;rewrite Keep;[exact L88|unfold outside_interval;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(grown_push_above_and_fields en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as(Above & _).
unfold gas_cell;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(full_stack_exit en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(caught_stack_push en z ev sp cap ex Mx Fr Ex S C Size (proj2 Limit) Body)as(_ & _ & Eq).
unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.

Theorem stack_phrase_placement {F}stmt(s t:state 64 F)ev rec l fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Px & Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13c7.same_record x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold gas_cell in *;now rewrite Mem]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(placement_stack_writer stmt s ev rec l M Fr Gap) M fuel) M stmt Check s r t (reached_root _ _) (conj Live(conj Pl L88)) Run Flow)).
Qed.
End Qz1b14.

Module Qz1b15.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1698 Qz13a5 Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz40a Qz7e Qz19d Qz5 Qz3 Qz4b Qz162.

Import Qzf4a Qz151 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table.




(* The heap floor at an iteration's start still holds at its finish_dispatch site (pop gap P1). *)



Import Qz1ac6 Qz1aec Qz1ab6 Qzdb Qz7f Qz46.
(* Pop adapter for P2: a heap-relocated deletion table is clear of any word outside its whole array span. *)
Lemma heap_ready_clear {F}(s:state 64 F) tab ok on oo oc size stride a:
deletion_ready s tab ok on oo oc size stride ->
(forall keys ord cap,gas_cell s tab 32=panSem.Word keys ->gas_cell s tab 48=panSem.Word ord ->
gas_cell s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->
forall ns,gas_cell s tab 40=panSem.Word ns ->w2n ns<scratchStart ->deletion_arrays_clear s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
rewrite(proj2 Ns)in N40;injection N40 as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & _)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold seg_apart;repeat split;lia.
Qed.
End Qz1b15.

Module Qz1b16.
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
Import Qz13eb.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->startup_stack s ev rec.
Hypothesis phrase:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma swap_call_invariant_mem (s t:state 64 F) item sp r:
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
apply(data u (set_locals (locals s) u) eq_refl eq_refl);exact(positions en u (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (data s en eq_refl eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_invariant_mem (s t:state 64 F) item r:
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
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x (empty_locals x) eq_refl eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_invariant_mem x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_invariant_mem x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_invariant_mem b (s t:state 64 F) r:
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
pose proof(op_swap_invariant_mem en u _ result M Fr A (data s en eq_refl eq_refl Live) Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End Qz1b16.

Module Qz1b17.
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
Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13be Qz13bf Qz13c7.
Import Qz2db Qz2ce Qz4ea Qz2cd Qz2cb Qz2e4.

Import Qz4f1 Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.

Import Qz1b14 Qz1b16 Qz13ec Qz13ea Qz1b10 Qz1b13 Qz1b12 Qz1b09 Qz1b03 Qz1b0f Qz1b06 Qz13a3 Qz13ce Qzef9 Qzedb Qz4eb Qz40a Qz162 Qz13cb Qz13cc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma packet_hp {F}(x:state 64 F) ev rec tail:packet_state x ev rec tail ->exists hp,heap_ptr_at x hp.
Proof.
intros((tab & keys & nodes & ord & cap & size & stride & _ & R & _) & _).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp & H & _);exists hp;exact H.
Qed.

Lemma packet_state_data {F}(x y:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->
packet_state x ev rec tail ->packet_state y ev rec tail.
Proof.
intros N D A Px;destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(packet_state_frame x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold allocated_through in *;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.

(* The SWAP dispatcher keeps the packet state, the bank placement and the log handle. *)
Theorem swap_dispatch_packet {F} b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
executing_stack_state s ev rec ->packet_state s ev rec tail ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\packet_state t ev rec tail /\bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\packet_state x ev rec tail /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(executing_stack_data x y ev rec D Sx)|split;[exact(packet_state_data x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold gas_cell in *;rewrite Mem;exact Lx].
- intros x(Sx & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx & Px & Plx & Lx) E Good.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(stack_phrase_packet stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(stack_phrase_placement stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx & Px & Plx & Lx) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(swap_keeps_packet x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold gas_cell in *;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.

Import Qz13d6 Qz2df Qz2d9 Qzed0 Qz2da Qz1bf Qzc Qz10 Qzf2b.
(* The full SWAP opcode step (bytes 144..159) keeps the packet state, placement and log handle, including the
   caught-exception handler. *)
Theorem swap_byte_packet {F}(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
executing_stack_state s ev rec ->packet_state s ev rec tail ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->
evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\packet_state t ev rec tail /\bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\packet_state z ev rec tail /\bank_placement z ev rec l /\gas_cell z ev 88=panSem.Word l).
{ intros z r Run Good;exact(swap_dispatch_packet b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Gl:globals t=globals u)by exact(f_equal (@globals 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qz1b17.

Module Qz1b18.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import extra.
Import Qz17 Qz1d Qz45b Qz51.
Import Qz13fe Qzf30 Qz13fb Qz13fd Qzef9 Qz13e8 Qz126.
Import Qz13fa Qz13ff.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma Same_mem(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F) E)(f_equal (@memaddrs 64 F) E)). Qed.
Theorem guarded_swap_preserves_mem (x t:state 64 F)key a b i j mx r:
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
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same_mem x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(Checked extended_swap_end u t r (or_introl eq_refl) (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem swapn_decode_preserves_mem (s t:state 64 F)imm r:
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
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(guarded_swap_preserves_mem x last (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem swapn_read_preserves_mem (s t:state 64 F)r:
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
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(swapn_decode_preserves_mem x last imm res Mu Fr Nval (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.



Theorem exchange_max_preserves_mem (s t:state 64 F)i j r:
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
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(guarded_swap_preserves_mem x last (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem exchange_selected_preserves_mem (s t:state 64 F)imm r:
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
exact(exchange_max_preserves_mem x t _ _ r (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (Same_mem s x E Live) Run Flow).
Qed.

Theorem exchange_locals_preserves_mem (s t:state 64 F)imm r:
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
apply(Same_mem t5 t ltac:(congruence)).
exact(exchange_selected_preserves_mem s5 t5 imm r M Fr Small eq_refl eq_refl (Same_mem s s5 eq_refl Live) E5 Flow).
Qed.

Lemma exchange_decode_preserves_mem (s t:state 64 F)imm r:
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
exact(exchange_locals_preserves_mem s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem exchange_read_preserves_mem (s t:state 64 F)r:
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
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(exchange_decode_preserves_mem x last imm res Mu Fr Nval Small (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.


End ExtendedSwapsMem.

Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma checked_swap_tail_mem stmt s t r:In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Proof. intros [<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem op_swapn_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_preserves_mem ev rec P Stack Data checked_swap_tail_mem Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem op_exchange_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_preserves_mem ev rec P Stack Data checked_swap_tail_mem Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End ChargedExtendedSwapsMem.


Lemma nullary_catalog_dispatch_mem {F}(s t:state 64 F)op f p (P:state 64 F->Prop) r:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->P x ->P y) ->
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
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qz1b18.

Module Qz1b19.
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
Import Qz50e.
Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13bf.
Import Qz2db Qz2ce Qz4ea.

Import Qz4f1 Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.

Import Qz1b14 Qz1b16 Qz1b10 Qz1b13 Qz1b12 Qz1b09 Qz1b03 Qz1b0f Qz1b06 Qz40a.

Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2.
Import Qzed7 Qzed8 Qz2b2 Qzed2 Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import Qz13ea Qz13eb.
Import Qz13ec Qz13fa Qz13ff Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1b17 Qz1b18 Qz13ee Qz1402 Qz1403 Qz13d6 Qz2df Qz2d9 Qzed0 Qz2da Qz1bf Qzc Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition xinv {F}(ev rec:word 64) tail l (x:state 64 F):=
executing_stack_state x ev rec /\packet_state x ev rec tail /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.

Lemma xinv_data {F}(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(executing_stack_data x y ev rec D Sx)|split;[exact(packet_state_data x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold gas_cell in *;rewrite Mem;exact Lx].
Qed.

Lemma xinv_phrase {F}stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx & Px & Plx & Lx) E Good.
destruct(nested_frame_geometry _ _ _ N)as((Fx & Gap & _) & _).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(stack_phrase_packet stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(stack_phrase_placement stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.

Lemma xinv_positions {F}(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx & Px & Plx & Lx) E.
destruct(nested_frame_geometry _ _ _ N)as((Fx & Gap & _) & _).
pose proof Fx as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(swap_keeps_packet x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold gas_cell in *;rewrite Fk by lia;exact Lx].
Qed.

(* positioned_swap_call keeps the invariant (mirror of executing_positioned_call). *)
Lemma xinv_positioned {F}(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinv ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinv_data u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positions en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

(* The extended swap opcodes (bytes 231/232) keep the invariant, including the caught-exception handler. *)
Theorem extended_swap_packet {F} exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinv ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinv_data x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinv ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinv ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinv ev rec tail l x)=>proj1(proj1 w))
|exact(fun x y D A=>xinv_data x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positioned x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qz1b19.

Module Qz1b1a.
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

Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13bf.
Import Qz2db Qz2ce Qz4ea.

Import Qz4f1 Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.

Import Qz1b14 Qz1b16 Qz1b13 Qz1b12 Qz1b06.








Import Qzef8.
Import Qzf05.
Import Qzf08 Qzf41 Qzf40.
Import Qz2f0 Qz4c Qz352 Qzd8c Qz950 Qz4ab Qz2e4.
Import Qz250 Qz1c2.
Import Qz13c5 Qz13c7.
Import Qz44e Qz2cd Qz2cb Qz13cf Qz13d1.
Import Qz13d3 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import Qz13ea Qz13eb.
Import Qz13ec Qz13fa Qz13ff Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1b17 Qz1b18 Qz13ee Qz1402 Qz1403 Qzed0 Qz2da.

Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz2f5 ProtectedGlobal Qz2b7 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz13d4 Qz13c4 Qz1218 Qzef9 Qz1219.
Import Qz13cb Qz13be Qz843.
Import Qz13d2 Qz13cc Qz13cd.
Import Qz1b19 Qz13d6 Qza4 Qz17 Qz1b0a Qz67b Qz1b10 Qz1b09 Qz1b03 Qz1b0f Qz13a3 Qz40a Qz162 Qz13ce.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma mapped_addrs {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_ & A)(_ & B);rewrite A,B;reflexivity. Qed.

(* The PUSH immediate suffix: a temporary heap buffer above hp (pointer rewound) and a checked stack phrase. *)
Theorem xinv_immediate_suffix {F}(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(executing_stack_floor s ev rec Ls)as Low.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n heap_limit)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:pair_packet s p q)by(destruct In as[E|In];[injection E as <- <-;exact(full_pair s ev rec Act)|exact(full_pair s p q(Tl p q In))]).
destruct(reserved_allocated s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(packet_state_frame s u root stack ev rec tail hp N Ps Hp (mapped_addrs s u M Mu)).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold gas_cell;rewrite Fk by lia;exact L88. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(xinv_phrase immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(xinv_data z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Import Qz7 Qz126 Qz710 Qz711 Qz71a Qz2f5 Qzef9 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250 Qz1c2 Qz2df Qz2d9 Qzed0 Qz2da Qz1bf Qzc Qz10 Qz1b13.

Lemma xinv_immediate_body {F}(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phrase (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phrase (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffix u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatch {F} b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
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
pose proof(xinv_immediate_body en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinv_data u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

(* The caught exception handler step at frame level, shared by the opcode frames. *)
Lemma xinv_caught {F}(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz & Pz & Plz & Lxz) Er Handler.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem xinv_push_byte {F}(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatch b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caught caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import Qz13ce Qzed6 Qz1b17 Qz1402 Qz1403 Qz13ec Qzf2b.
(* Opcodes whose leaf is a checked stack phrase keep the invariant. *)
Theorem xinv_static_byte {F}(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phrase leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caught caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

(* All bytes the banked driver places (extended bank bytes) keep the packet invariant. *)
Theorem xinv_extended_bank_byte {F}(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packet false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packet true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls & Ps & Pl & L88).
exact(swap_byte_packet s t root stack ev rec tail l b (conj Lo Up) Fetch M N Ls Ps Pl L88 Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byte s t root stack ev rec tail l hp b (conj A B) Fetch M N Hp Hi Live Call).
* exact(xinv_static_byte s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qz1b1a.

Module Qz1b1b.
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
Import Qz2ed Qz2ee Qz2df Qz1bf Qz50.
Import Qz2ef Qz93d Qz7e.
Theorem frame_start_bound_result {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\ reached (function_body guestFn_frame_start) s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v /\state_frame before=state_frame z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
assert(Inside:reached (function_body guestFn_frame_start) s prologue entry)by(exact(frame_start_reaches_prologue s C Tick)).
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End Qz1b1b.

Module Qz1b1c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import Qz1965 Qzedb Qz1147 Qze7a Qz6db Qz6da Qz4ac Qz38f Qz2a5 ProtectedGlobal Qz390 Qz2f5 Qz43e Qz444 Qz5 Qz17 Qz1d Qz1a3 Qz7e Qz1 Qzdb Qze5 Qz46.
Open Scope N_scope.

Lemma placed_stack_from_fields {F}(s t:state 64 F)ev:
placed_stack s ev ->
(forall a,operand_stack_field ev a ->memory t a=memory s a) ->
(exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp /\w2n fp<=w2n top<=w2n ev) ->
placed_stack t ev.
Proof.
intros (base & sp & cap & oldfp & oldtop & B & S & C & Size & Limit & Floor & Fit & _) Cells
(fp & top & Fp & Top & Lower & Order & Upper).
assert(W:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.

Lemma snapshot_placed_fields {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->globals t=globals s ->
(forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->placed_stack t ev.
Proof.
intros Fr Gap St G Keep;apply(placed_stack_from_fields s t ev St).
- intros a W;apply Keep;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Lo & Ord & Hi).
exists fp,top;rewrite G;auto.
Qed.

Lemma depth_stack_from_fields {F}(s t:state 64 F)ev raised v:
code s=guest_table ->placed_stack s ev ->evaluate(depth_prepare,s)=(preparation_outcome raised v,t) ->
(forall a,operand_stack_field ev a ->memory t a=memory s a) ->placed_stack t ev.
Proof.
intros C Stack Run Cells;apply(placed_stack_from_fields s t ev Stack Cells).
destruct Stack as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
assert(Initial:scratch_order(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:before_depth_marks s (w2n ev) 0)by(intros st sh tail R _;exact(depth_reached_order s st _ _ C Initial R eq_refl)).
destruct(depth_post s (w2n ev) 0 C Marks (depth_prepare,s)(reached_root _ _)depth_locally_safe _ _ Run
ltac:(destruct raised;exact Logic.I)(N.le_0_l _) Initial)as(f & p & Fz & Tz & Bounds).
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as <-;exists fp,p;rewrite K;auto.
Qed.
End Qz1b1c.

Module Qz1b1d.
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
Import Qz13d3 Qz121a Qz1965 Qz1b1c Qz1219 Qzef9 Qz62f Qz5f Qz13b3 Qz6d1 Qz4ac Qz13c1 Qz73e Qz390 Qz490 Qz46a Qz469 Qzedb Qz1a2 Qz46 Qz7f Qz17 Qz2b2 Qz2e4 Qzeab Qz2ff Qz46c Qz4c Qz4d.
Definition operand_fields_preserved {F}(s t:state 64 F)ev:=
forall a,operand_stack_field ev a ->memory t a=memory s a.
End Qz1b1d.

Module Qz1b1e.
Import Base Classical.
Import words.
Import string.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz51 Qz17 Qz2ee Qz4e0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Continuation.
Context {F:Type}.
Definition continues_zero (r:option(result 64)) := match r with
| None => True | Some(panSem.Return v) => v=ValWord(n2w 0) | _=>False end.
Definition preserves_zero (p:prog 64):=forall (s t:state 64 F) r,mapped s ->
evaluate(p,s)=(r,t) ->continues_zero r ->memory_globals t=memory_globals s.
Lemma zero_read p:read_only index_allow p=true ->preserves_zero p.
Proof. intros A s t r M E _;exact(read_only_sound _ index_allow_sound p A s t r (proj1 M) E). Qed.
Lemma zero_seq a b:preserves_zero a ->preserves_zero b ->preserves_zero(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as <- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r (mapped_preserved _ _ _ _ H M) E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:preserves_zero a ->preserves_zero b ->preserves_zero(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _ <-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:preserves_zero p ->preserves_zero(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _ <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z) end.
Qed.
Lemma zero_bind key sh f args p:index_allow f=true ->preserves_zero p ->preserves_zero(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _ <-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _ <-;reflexivity].
destruct(clock s=?0);[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(index_allow_sound _ A _ _ _ _ L (set_locals ls(dec_clock s)) u o (proj1 M) B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _ <-;exact Eq].
destruct(_ && _)%bool;[|injection E as _ <-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z (mapped_preserved _ _ _ _ B M) Y Z) Eq) end.
Qed.
Lemma ordinary_no_return f args (s t:state 64 F) v:
evaluate(Call(Some(None,None)) f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma zero_finish g f args:preserves_zero(Seq (If g (Call(Some(None,None)) f args) Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as <- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply ordinary_no_return;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as <- <-;discriminate Z.
Qed.
Theorem prologue_dispatch_zero:preserves_zero prologue_dispatch.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply zero_finish|apply zero_read;reflexivity]]|apply zero_read;reflexivity]|apply zero_read;reflexivity].
Qed.
End Continuation.
End Qz1b1e.

Module Qz1b1f.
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
Import Qz464 Qz350 Qz466 Qz461 Qz45b Qz45f Qz31f.
Import Qz49 Qz1b1e Qz467 Qz123.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End Qz1b1f.

Module Qz1b20.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz196 Qz19d Qz1.
Import Qz46a Qz4d Qz4c Qz46 Qz1c1 Qzd7 Qz8c.
Local Opaque evaluate guest_table guestAst.
Import Qzdb Qz2f5 Qz942 Qz352 Qzfcc Qz2ee Qz51.
Definition dispatch_journal_calls:=let fs:=call_closure 5000 [] [strlit "run_precompile";strlit "precompile_index"] in fun f=>memb f fs.
Example dispatch_journal_check:
List.forallb(entry_ok(strlit "journal_n")dispatch_journal_calls)(functions guestAst)=true /\
keeps_key(strlit "journal_n")dispatch_journal_calls prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_free_journal_count {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(prologue_domains s t ev msg r Ev Ptr Run Good)as(Dp & Dm).
destruct(ordinary_prologue_dispatch s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u & Tail & End).
rewrite(f_equal snd End:globals t=globals u).
exact(run_keeps_key _ _ (proj1 dispatch_journal_check)(prologue_dispatch,prologue_entry s msg) C (proj2 dispatch_journal_check) r u Tail).
Qed.
End Qz1b20.

Module Qz1b21.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz196 Qz19d Qz1.
Import Qz46a Qz4d Qz4c Qz46 Qz1c1 Qzd7 Qz8c.
Local Opaque evaluate guest_table guestAst.
Import Qzdb Qz2f5 Qz942 Qz352 Qzfcc Qz2ee Qz51.
Import Qz1b1b Qz1b20 Qz2ed Qz2ef Qz50.
Definition catch_journal_calls:=let fs:=call_closure 5000 [] [strlit "frame_exception"] in fun f=>memb f fs.
Example catch_journal_checked:
List.forallb(entry_ok(strlit "journal_n")catch_journal_calls)(functions guestAst)=true /\
keeps_key(strlit "journal_n")catch_journal_calls startup_catch=true /\
keeps_key(strlit "journal_n")catch_journal_calls startup_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem transfer_free_start_count {F}(s t:state 64 F) ev msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(frame_start_bound_result _ _ _ C Run)as(en & z & before & last & Entry & Code & Inside & Path & Tail & End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,state_frame u=state_frame v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite <-(Same _ _ Entry);apply(transfer_free_journal_count en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
assert(Cb:code before=guest_table).
{ rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(run_keeps_key _ _ (proj1 catch_journal_checked)(startup_tail,before) Cb (proj2(proj2 catch_journal_checked)) _ _ Tail).
change(J before=J s).
destruct Path as[(v & B & _ & S)|(err & handler & B & _ & S & Ch & H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(run_keeps_key _ _ (proj1 catch_journal_checked)(startup_catch,handler) Ch (proj1(proj2 catch_journal_checked)) _ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End Qz1b21.

Module Qz1b22.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz196 Qz19d Qz1.
Import Qz46a Qz4d Qz4c Qz46 Qz1c1 Qzd7 Qz8c.
Local Opaque evaluate guest_table guestAst.
Theorem reached_snapshot_matches {F}(start x:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start process_launch_tail x ->exists w,eval x (gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz1d.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:exists w,has_word z(strlit "snapshot")w /\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H)as[w ->];exists w end.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>
pose proof(returned_expression _ _ _ _ B)as Val;
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B)as Data;
change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w & Val & Journal);exists w.
assert(Store:evaluate(snapshot_store,z)=(None,x))by assumption.
assert(G:=proj2(store_keeps_bindings _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[snapshot_store evaluate_body gas_addr eval extra.OPT_MMAP]in E;
destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec & Cur).
destruct(stored_word z x (gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot")) _ w (gas_address_eval z _ rec 24 Cur) Val Store)as(Domain & W & _).
apply(read_stored_scalar x _ (rec+n2w 24)%w _);[apply gas_address_eval;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End Qz1b22.

Module Qz1b23.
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
Import Qze5 Qz4c.
Local Opaque guestAst guest_table evaluate.
Import Qz94f Qzd8e Qzaf0 ProtectedGlobal Qz2f5 Qzecc Qzecf Qz1 Qz2ff Qz4b Qz162 Qzde8 Qzd6b Qz7f Qz17.
Import Parameters.

Import Qzed0 Qz4df Qzaef Qz1bf Qz25d Qzaee Qzd8e Qz2ee.
Lemma quiet_start_journal {F}(s t:state 64 F) child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+ exact(eq_trans(f_equal(fun g=>FLOOKUP g (strlit "cur_cont"))Gt) Cur).
+ exact(f_equal(fun g=>FLOOKUP g (strlit "journal_n"))Gt).
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(handler_stops_pc st u child rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) exception_fn _ st u _ (proj1 Mst) Hand);vm_compute;reflexivity. }
pose proof(f_equal (@memory_globals F) Res)as Before;change(memory_globals before=memory_globals u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g (strlit "journal_n"))Gt))]. }
destruct Pre as(R & K);destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.

Definition journal_matches {F}(s:state 64 F) rec :=
exists w,gas_cell s rec 24=panSem.Word w /\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem quiet_start_matches {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
journal_matches s rec ->journal_matches t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run (w & At & Key).
destruct(quiet_start_table_words _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_ & Keep).
pose proof(quiet_start_journal _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold gas_cell in *;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200) in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1b23.

Module Qz1b24.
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
Import Qz93d Qz1a3 Qz946 Qz490 Qzd8e Qzed0 Qz25d Qz2ee Qz50.
Local Opaque evaluate guest_table guestAst.
Import Qz1b1f.
Import Qz2ff Qz1b21 Qz1b22 Qz1b23 Qzf4d Qz94f.
Import Qz45b Qze5 Qz1b1b Qzed0 Qz352 Qz2f5.
Example prologue_keeps_active_pair:
keeps_key(strlit "ev")leaves_active prologue=true /\keeps_key(strlit "cur_cont")leaves_active prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem startup_protected_cell {F}(s t:state 64 F) ev rec a ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->memory z a=memory en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z),
(Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [] eq_refl Mst Em V R Fr Gap Loc Hand)as(_ & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R & Word);destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_ & Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End Qz1b24.

Module Qz1b25.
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
Import Qz13d3 Qz121a Qz1965 Qz1b1c Qz1219 Qzef9 Qz62f Qz5f Qz13b3 Qz6d1 Qz4ac Qz13c1 Qz73e Qz390 Qz46a Qz469 Qzedb Qz1a2 Qz46 Qz7f Qz17 Qz2b2 Qz2e4 Qzeab Qz2ff Qz46c Qz4c Qz4d.
Import Qz1b1d Qz38f Qzc Qz10 Qz4ab Qzd8c Qzed0 Qz45b Qz2f1 Qz51 Qzd8e Qz8c Qz490 Qz2ee Qz150 Qz946.

Definition depth_operand_fields {F}(start:state 64 F) lower:=forall s en fin ev rec v,
reached Qz1d.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
operand_fields_preserved en fin ev.

Import Qz1b24 Qz467 Qz466 Qz45f Qz464 Qz52 Qz31c Qz31f Qz461 Qz1919.
End Qz1b25.

Module Qz1b26.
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

Local Opaque guest_table guestAst.

Import Qz13b1 Qzee2 Qz46 Qzd8a Qzee3 Qz4eb Qz1965 Qz1b25 Qz1b1d Qz4b1 Qz2e4 Qzeab Qz22 Qz437 Qz1a3 Qz31c Qz60f Qz5f Qz946.
Definition buffer_header_field (ev a:word 64):=exists i,List.In i [24;32;40] /\ a=(ev+n2w i)%w.
Definition prepared_layout_field (ev a:word 64):=operand_stack_field ev a \/buffer_header_field ev a.
Lemma prepared_layout_offset ev a:prepared_layout_field ev a ->
exists i,List.In i [8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i & I & ->)|(i & I & ->)];exists i;split;auto;cbn in *;tauto. Qed.
Lemma depth_layout_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->prepared_layout_field ev a ->(off=192 \/ off=200) ->
Qzee2.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(prepared_layout_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.


Theorem depth_prepare_layout_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->prepared_layout_field ev a ->
(forall p s,reached depth_prepare en p s ->Qzee2.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(prepared_layout_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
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
* rewrite(depth_layout_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(depth_layout_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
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







Lemma declarations_keep_word_locals {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->Qzee2.word_locals s ->Qzee2.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as <-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;exact(IH _ _ E W).
Qed.
End Qz1b26.

Module Qz1b27.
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
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce.
Lemma direct_dispatch_offsets_cell {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,List.In i [48;56;80] ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_separate en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Theorem dispatch_exact_offsets_from_accounts input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,List.In i [48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@tracked_word F addr(memory en addr))end.
assert(Keep:preserves_phrase dispatch_body en P dispatch_body).
{ refine(invariant_check_sound _ _ P (tracked_word_frame addr(memory en addr)) semantic_dispatch_leaf semantic_dispatch_callee _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold semantic_dispatch_leaf in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ C _ _ Visit) E) Val).
+ apply dispatch_copy_exact in Copy;subst p.
refine(preserves_plain_call dispatch_body en P (tracked_word_frame addr(memory en addr)) None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(dispatch_copy_separates_scratch start u b ls rt addr M
(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root At) Enter Floor)as Foot.
pose proof(path_code _ _ C _ _ At)as Cu;unfold P,tracked_word in *;
rewrite(run_memory_cell b (set_locals ls(dec_clock u))addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,tracked_word in *;
rewrite(direct_dispatch_offsets_cell en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor (fun i H=>Away i (in_or_app [48;56;80] [64;72;184;192] i (or_introl H))) Visit Direct E);exact Val.
- intros p f args H Here;unfold semantic_dispatch_callee in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i (or_intror H)). }
pose proof(separated_fee_writes s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz2b8.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold query_name in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _ (reached_root _ _) eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qz1b27.

Module Qz1b28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz38f Qz7e Qz3 Qz5 Qz17 Qzdb Qz6c4 Qz4ab Qzd8a Qz4c6 Qz6c6.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qzdcc Qz99b.
Definition delegation_body_test(p:prog 64):=match p with
|Dec a _ _ (Dec b _ _ (Dec c _ _ (DecCall d _ _ _ _)))=>
bool_decide(a=strlit "msg") && bool_decide(b=strlit "te") &&
bool_decide(c=strlit "benv") && bool_decide(d=strlit "written")
|_=>false end.
Definition outside_delegation f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:
forallb(cut_entry delegation_site delegation_body_test outside_delegation)(functions guestAst)=true /\
before_cut delegation_site delegation_body_test outside_delegation depth_prepare=true /\
before_cut delegation_site delegation_body_test outside_delegation deleg_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_requires_authorizations {F}(en entry:state 64 F) ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->
reached depth_prepare en deleg_body entry ->exists te count,
gas_cell en msg 8=panSem.Word te /\gas_cell en te 152=panSem.Word count /\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init End At)as(q & x & Call & Site & _).
destruct(gas_cell en msg 8)as[te]eqn:T;destruct(gas_cell en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(empty_depth_no_delegation en x ev msg te q (proj1 M) E Dom Message T N Site);congruence.
Qed.
End Qz1b28.

Module Qz1b29.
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

Import Qz6c9 Qz1b28.
Definition authorization_word_sites {F}(en:state 64 F) msg addr:=
forall te count,gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Theorem initialized_delegation_word input ctxt s0 k en ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start depth_prepare en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->scratchStart<=w2n addr ->
(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->authorization_word_sites en msg addr ->
forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz7e.entry_call s(strlit "set_delegation")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(path_code _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Body:reached depth_prepare en deleg_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Msg Body)as(te & count & Te & N & Pos).
pose proof(reached_trans _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
apply(delegation_data_footprint input ctxt s0 k entry ev addr D Hit (eq_trans G Ev) Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(delegation_cases f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(heap_table_constructor_writes start u p xs q loc sh addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Hit V) Call H Floor).
- exact(delegation_nibble_writes input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End Qz1b29.

Module Qz1b2a.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Qz1d Qz7e Qz19d Qz4c6 Qz31f Qz51 Qz98e Qze59 Qz973 Qzed6.
Definition reached_dispatch_setter_tables {F}(start:state 64 F):Prop:=
forall en site s xs b ls rt,reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en site s ->calls_here site(strlit "htab_set")xs ->
Qz7e.entry_call s(strlit "htab_set")xs b ls rt ->
forall field h tab key,field_table_entry(set_locals ls(dec_clock s))field h tab key ->
bounded_setter_table(set_locals ls(dec_clock s))tab \/reusable_setter_table(set_locals ls(dec_clock s))tab.
End Qz1b2a.

Module Qz1b2b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz975 Qz6ca Qz3 Qz93e Qz12c8 Qz19d Qz7e Qz40a Qz12c9 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz4d1.
Local Example log_floor_checks:
check_marks [] log_body=true /\writes_other_heap log_body=true /\
excludes_site mem_init_mark after_memory_init log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem log_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached log_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor log_body en floor Code NoReset replay_writes_destination
(proj2(proj2(proj2 ProofBatch0064.Qz12c9.replay_heap_observers_checked))) Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma log_local_output_buffer {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached log_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(log_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Definition log_record_store (p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;panLang.Const off]) _=>bool_decide(k=strlit "log") && (w2n off<=?32)
|_=>false end.
Definition log_address_copy(p:prog 64):=match p with
|panLang.Call _ f [Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20)
|_=>false end.
Theorem log_record_layout {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en p caller ->log_record_store p=true ->placed_lexical_buffer caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(log_local_output_buffer en en caller _ p floor 40 (strlit "log") log_record_store C A (reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit). Qed.
Theorem log_address_layout {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en p caller ->log_address_copy p=true ->placed_lexical_buffer caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(log_local_output_buffer en en caller _ p floor 24 (strlit "log_address") log_address_copy C A (reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit). Qed.

Import Qz46b.


Import Qz1 Qz46.
Import Parameters.
Theorem log_store_address {F}(en caller:state 64 F)floor off value dst:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en (Store(increment(strlit "log")off)value) caller ->w2n off<=32 ->
eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst /\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:log_record_store(Store(increment(strlit "log")off)value)=true).
{ change((true && (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(log_record_layout en caller floor _ C A At Test)as(base & Ptr & Low & High).
rewrite(increment_eval caller _ base off Ptr)in Address;injection Address as <-.
replace (w2n(base+off)%w) with (w2n base+w2n off);[change(w2n Qz4b.heap_limit)with scratchStart in High;lia|].
symmetry;rewrite <-(n2w_w2n off) at 1;rewrite frame_slot_offset by(change(w2n Qz4b.heap_limit)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.

Import extra.
Theorem log_address_copy_window {F}(en caller:state 64 F) floor src dst from len:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en (panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]) caller ->
extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->
floor<=w2n dst /\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(log_address_layout en caller floor _ C A At eq_refl)as(base & Ptr & Low & High).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as <- _ <-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qz4b.heap_limit)with scratchStart in High;lia.
Qed.
End Qz1b2b.

Module Qz1b2c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz975 Qz6ca Qz3 Qz93e Qz12c8 Qz19d Qz7e Qz40a Qz12c9 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz4d1.
Local Example emitter_floor_checks:
check_marks [] emitter_body=true /\writes_other_heap emitter_body=true /\
excludes_site mem_init_mark after_memory_init emitter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem emitter_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached emitter_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor emitter_body en floor Code NoReset replay_writes_destination
(proj2(proj2(proj2 ProofBatch0064.Qz12c9.replay_heap_observers_checked))) Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma emitter_buffer_at {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached emitter_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(emitter_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Import Qz1b2b.
Definition emitter_topics_write(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "memzero")
|_=>false end.
Definition emitter_data_write(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32")
|_=>false end.

Theorem emitter_write_buffers {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en p caller ->
(log_record_store p=true ->placed_lexical_buffer caller(strlit "log")40 floor) /\
(emitter_topics_write p=true ->placed_lexical_buffer caller(strlit "topics")96 floor) /\
(emitter_data_write p=true ->placed_lexical_buffer caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(emitter_buffer_at en en caller _ p floor 40 (strlit "log") log_record_store C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 96 (strlit "topics") emitter_topics_write C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 32 (strlit "data") emitter_data_write C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
Qed.

Definition emitter_publishes(k:varname)(p:prog 64):=match p with
|Store _ (Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma emitter_published_buffers {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en p caller ->
(emitter_publishes(strlit "topics")p=true ->placed_lexical_buffer caller(strlit "topics")96 floor) /\
(emitter_publishes(strlit "data")p=true ->placed_lexical_buffer caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(emitter_buffer_at en en caller _ p floor 96 (strlit "topics") (emitter_publishes(strlit "topics")) C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(change(retains_allocated_buffer (strlit "topics") 96 (emitter_publishes(strlit "topics")) false emitter_body=true);vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 32 (strlit "data") (emitter_publishes(strlit "data")) C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(change(retains_allocated_buffer (strlit "data") 32 (emitter_publishes(strlit "data")) false emitter_body=true);vm_compute;reflexivity) At Hit).
Qed.
End Qz1b2c.

Module Qz1b2d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz975 Qz6ca Qz3 Qz93e Qz12c8 Qz19d Qz7e Qz40a Qz12c9 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz4d1.
Import Qz1b2c Qz1b2b Qz1738 Qz46b Qz1250 Qza4 Qzef3 Qz14f Qz2b8 Qz46 Qz1 Qz63 Qz1016 Qz4b.
Import finite_map.
Import lemmas.
Import Qz4bd Qz4c Qz2f0 Qz466 Qz45f.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites log_record_store emitter_body=
[put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.

Theorem emitter_store_frame {F}(en x t:state 64 F) floor q r a:
code en=guest_table ->global_word en(strlit "vm_system_address") ->allocated_through floor(globals en) ->
lreach emitter_body en q x ->log_record_store q=true ->evaluate(q,x)=(r,t) ->launch_flow r ->
w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(emitter_write_buffers en x floor q C Floor Site)Mark)as(base & Log & Bound & High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(normal_store_flow _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(stored_word x t _ _ _ w(increment_eval _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(change(w2n heap_limit)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(emitter_published_buffers en x floor q C Floor Site)as(Topics & Data).
destruct(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Site)Sys)as(address & Addr).
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0 (Var Global(strlit "vm_system_address")) address ltac:(lia) Addr eq_refl).
- destruct(Topics eq_refl)as(w & V & _);exact(Put 8 (Var Local(strlit "topics")) w ltac:(lia) V eq_refl).
- exact(Put 16 (Const(n2w 3)) (n2w 3) ltac:(lia) eq_refl eq_refl).
- destruct(Data eq_refl)as(w & V & _);exact(Put 24 (Var Local(strlit "data")) w ltac:(lia) V eq_refl).
- exact(Put 32 (Const(n2w 32)) (n2w 32) ltac:(lia) eq_refl eq_refl).
Qed.
End Qz1b2d.

Module Qz1b2e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz975 Qz6ca Qz3 Qz93e Qz12c8 Qz19d Qz7e Qz40a Qz12c9 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz4d1.
Import Qz1b2c Qz1b2b Qz1738 Qz46b Qz1250 Qza4 Qzef3 Qz14f Qz2b8 Qz46 Qz1 Qz63 Qz1016 Qz4b.
Import finite_map.
Import lemmas.
Local Definition target_off(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[target_off off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[target_off off;Const(n2w len)].
Local Example topic_calls:
collect_sites emitter_topics_write emitter_body=[copy_at 0 (Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44 (Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76 (Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.

Local Lemma topic_address {F}(s:state 64 F)base off:
has_word s(strlit "topics")base ->eval s(target_off off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold target_off;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(increment_eval _ _ _ _ Ptr)]. Qed.

Local Example topic_decls:
FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)) /\
FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma topic_copy_frame {F}(x z:state 64 F)src off size body ls rt v a base:
code x=guest_table ->has_word x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n heap_limit ->off+size<=96 ->
entry_call x(strlit "memcpy")[target_off off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter (proj1 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter (proj1 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(topic_address x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n heap_limit)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply(copied_range _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run);left;lia.
Qed.
Local Lemma topic_zero_frame {F}(x z:state 64 F)off size body ls rt v a base:
code x=guest_table ->has_word x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n heap_limit ->off+size<=96 ->
entry_call x(strlit "memzero")[target_off off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter (proj2 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter (proj2 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(topic_address x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n heap_limit)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in *.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(memzero_separate_range en (base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(run_memory_cell(function_body guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem emitter_topic_frame {F}(en x z:state 64 F) floor q f args body ls rt v a:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en q x ->emitter_topics_write q=true ->
calls_here q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(emitter_write_buffers en x floor q C Floor Site))Mark)as(base & Ptr & Bound & High).
pose proof(lreach_code _ _ _ _ C Site)as Cx.
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(topic_copy_frame x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia) High _ Enter Run);lia|
refine(topic_zero_frame x z _ _ body ls rt v a base Cx Ptr ltac:(lia) High _ Enter Run);lia].
Qed.
End Qz1b2e.

Module Qz1b2f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Import Qz4b Qz657 Qz2bc Qz162 Qz17 Qzc Qz10 Qz18a Qz7f Qz7e.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qzdef ProtectedGlobal Qz2a5 Qz2b7 Qz18a4 Qzf0b Qzde9 Qz95b Qz13ae Qz46 Qzdb Qz2ff.
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation append:=(function_body guestFn_log_append).
Local Definition helpers:=map strlit ["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left add_arena_routine helpers allocator_only.
Local Definition registration_names:=map strlit ["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p &&forallb(fun k=>call_global_check k(preserves_key k 8)p)registration_names)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem transfer_log_heap_frame {F}(s t:state 64 F)b hp ret:
List.In b [emitter;append] ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists top,table_heap_frame s t hp top /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@credit_effect(allocated_through(w2n hp))F b).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F b).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t _ M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M (ex_intro _ hp(conj Ptr Al)) E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
assert(Names:forall k,List.In k registration_names ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 8) _ (proj1(forallb_forall _ _) Keys k K) s t _ (proj1 M) E). }
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.

Import Qze5 Qz1 Qz19d.
Import lemmas.
End Qz1b2f.

Module Qz1b30.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz975 Qz6ca Qz3 Qz93e Qz12c8 Qz19d Qz7e Qz40a Qz12c9 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz4d1.
Import Qz1b2c Qz1b2b Qz1738 Qz46b Qz1250 Qza4 Qzef3 Qz14f Qz2b8 Qz46 Qz1 Qz63 Qz1016 Qz4b.
Import finite_map.
Import lemmas.
Import Qz4bd Qz4c Qz2f0 Qz466 Qz45f.
Import Qz1b2d Qz1b2e Qz1b2f Qz6ac Qz18a4 Qzf0b Qzde9 Qz162 Qz195d Qz1233 Qz944 Qz945 Qzdb Qz13ae Qz95b Qz123 Qz51 Qz50 Qz17.
Import Parameters.
Local Abbreviation append:=(function_body guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=neutral_statement q ||log_record_store q.
Local Example log_checked:invariant_check leaf allows emitter_body=true /\forallb evm_quiet_fn names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example data_site:collect_sites emitter_data_write emitter_body=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition first_append_layout {F}(en:state 64 F):=forall q x args b ls rt,
lreach emitter_body en q x ->calls_here q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->
let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append /\has_word call(strlit "e")ev /\has_word call(strlit "log")log /\
gas_cell call ev 88=Word l /\gas_cell call l 0=Word data /\gas_cell call l 8=Word(n2w 0) /\gas_cell call l 16=Word(n2w 4) /\
scratchStart<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev.

Theorem transfer_log_older_words {F}(en t:state 64 F) hp ret:
mapped en ->global_word en(strlit "vm_system_address") ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
first_append_layout en ->evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(lexical_phrase_check emitter_body en P Same leaf allows _ _ emitter_body (proj1 log_checked) en _ t (lr0 _ _) eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0063.Qz1233.neutral_statement_sound emitter_body en P Same (proj1 M) q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(emitter_store_frame en x y(w2n hp)q r a(proj1 M) Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k & K & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(lreach_code _ _ _ _ (proj1 M)At)as C.
destruct(quiet_call_finishes_as_return x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x)) y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(allocating_call_memory vs b ls rt (dec_clock x)y value L C Ex)).
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:emitter_data_write q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(emitter_write_buffers en x(w2n hp)q(proj1 M) Floor At))Mark)as(data & D & B & High).
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite data_site in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(has_word x(strlit "data")out)in Ep;unfold has_word in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(u256_writes (set_locals ls(dec_clock x)) y data value C Out ltac:(pose proof(w2n_lt heap_limit);lia) Ex));left;lia.
+ destruct(Layout q x args b ls rt At Here Enter)as(ev & log & l & data & -> & Ev & Lg & L & D & N & Cap & Above & Gap & Span).
apply(append_with_spare_slot (set_locals ls(dec_clock x)) y ev log l data (n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity) Ex a).
* intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt ev);lia);change(w2n heap_limit)with scratchStart in Max;lia.
* rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.

Import Qz18a3 Qz18a4.
Theorem registered_transfer_log {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word64->Prop) ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->global_word en(strlit "vm_system_address") ->
first_append_layout en ->evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(transfer_log_older_words en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(transfer_log_heap_frame en t emitter_body h ret (or_introl eq_refl) M Ptr Al Max Run Words)as(top & Frame & Names & Ix).
split;[exact(registered_table_heap_frame en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End Qz1b30.

Module Qz1b31.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import Qz191 Qz7e Qz100d Qz5 Qz3.

Open Scope N_scope.

Section LinearPrefix.
Variables (mark atom:prog 64->bool) (binding:funname->bool).

Fixpoint lexical_spine_frame_check (p:prog 64):bool:=
if mark p then true else
match p with
| Seq a b=>atom a &&lexical_spine_frame_check b
| Dec _ _ _ b=>lexical_spine_frame_check b
| DecCall _ _ f _ b=>binding f &&lexical_spine_frame_check b
|_=>false
end.

Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,
lreach root start p s ->atom p=true ->
evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,
lreach root start(DecCall k sh f args tail)s ->binding f=true ->
Qz7e.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
memory mid cell=memory s cell.

Theorem lexical_spine_keeps_cell p (s finish:state 64 F) target:
lexical_spine_frame_check p=true ->lreach root start p s ->
caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[
|key sh e body st val Unmarked Eval Shape Tail IH
|left right st mid Unmarked Eval Tail IH
|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left & Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call & Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End Qz1b31.

Module Qz1b32.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a3 Qz117d Qzc2c Qz684 Qzddd Qz130 Qze2 Qz8c Qz1b Qz123 Qz51 Qz52 Qz44 Qz49 Qz4d Qz1a2 Qz50 Qz7e Qz31f Qz19d Qz5 Qz3 Qz1 Qz1d Qz93e.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition move_ether_body:=function_body guestFn_move_ether.
Local Definition balance_arguments key:list(exp 64):=
[panLang.Load quad_shape(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition load_account key addr tail:prog 64:=
DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition commit_at key addr:prog 64:=
panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition move_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition recipient_add:prog 64:=
panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(balance_arguments(strlit "r")).
Local Definition recipient_body:prog 64:=
load_account (strlit "r")(strlit "recipient")
(Seq(copy_local_account(strlit "r"))(Seq recipient_add
(Seq(copied_balance_store_at(strlit "r"))(Seq(commit_at(strlit "r")(strlit "recipient"))move_return)))).
Local Definition sender_sub:prog 64:=
DecCall(strlit "nb")quad_shape(strlit "u256_sub")(balance_arguments(strlit "s"))
(Seq(copied_balance_store_at(strlit "s"))(Seq(commit_at(strlit "s")(strlit "sender"))recipient_body)).
Local Definition checked_balance_test:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition sender_test:prog 64:=
DecCall(strlit "lt")One(strlit "u256_lt")(balance_arguments(strlit "s"))
(Seq checked_balance_test(Seq(copy_local_account(strlit "s"))sender_sub)).

Local Example move_ether_shape:
move_ether_body=load_account (strlit "s")(strlit "sender")sender_test.
Proof. reflexivity. Qed.

Local Example get_account_decl:
FLOOKUP guest_table(strlit "get_account")=
Some([(strlit "addr",One)],(function_body guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:
FLOOKUP guest_table(strlit "modify_state_commit")=
Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:
FLOOKUP guest_table(strlit "u256_add")=
Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_u256_add,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:
FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",quad_shape)],(move_ether_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table move_ether_body.

Definition returning_transfer_cells_from {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Local Lemma loaded_account_keeps_cell {F} root(start s t:state 64 F)key addr tail ret a:
code s=guest_table ->returning_transfer_cells_from root start a ->
reached root start(load_account key addr tail)s ->
evaluate(load_account key addr tail,s)=(Some(panSem.Return ret),t) ->
exists en last:state 64 F,reached root start tail en /\
evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a /\
memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.

Local Lemma commit_account_keeps_cell {F} root(start s t:state 64 F)key addr a:
code s=guest_table ->returning_transfer_cells_from root start a ->
reached root start(commit_at key addr)s ->
evaluate(commit_at key addr,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(returning_local_call s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)
as(body & ls & rt & value & out & Enter & Body & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(function_body guestFn_modify_state_commit)
(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(state_frame t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.

Local Lemma returning_path_then {F} root(start s t:state 64 F)p q ret:
no_return p=true ->reached root start(Seq p q)s ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\
reached root start p s /\reached root start q mid.
Proof.
intros No At Run.
destruct(seq_return_after _ _ _ _ _
(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid & First & Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.

Local Lemma balance_test_keeps_memory {F}(s t:state 64 F):
evaluate(checked_balance_test,s)=(None,t) ->memory t=memory s.
Proof.
unfold checked_balance_test;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.

Local Lemma recipient_balance_frame input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1d.entry_call start root scope ->
returning_transfer_cells_from root scope a ->scratchStart<=w2n a ->
reached root scope recipient_body s ->
evaluate(recipient_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(path_code Qz1d.entry_call start Code _ _ Root)as ScopeCode.
destruct(loaded_account_keeps_cell root scope s t _ _ _ ret a
(path_code root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(returning_path_then _ _ _ _ (copy_local_account(strlit "r")) _ ret eq_refl En Tail)
as(mid & Copy & Next & AtCopy & AtNext).
destruct(initialized_copy_local_account input ctxt initial k (strlit "r")en mid a D (reached_trans _ _ _ _ _ _ Root AtCopy)
(path_code root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & Copied).
destruct(returning_path_then _ _ _ _ recipient_add _ ret eq_refl AtNext Next)
as(sum & Add & StoreTail & AtAdd & AtStore).
pose proof(path_code root scope ScopeCode _ _ AtAdd)as Cm.
destruct(returning_local_call mid sum(Some(strlit "nb"))(strlit "u256_add")(balance_arguments(strlit "r"))Add)
as(body & ls & rt & value & out & (vs & Args & Lookup & Clock) & Pure & Frame & Bind).
rewrite Cm in Lookup.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_add") eq_refl vs body ls rt
Lookup (set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(state_frame sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:has_word sum(strlit "r")base).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(assigned_return_shape mid sum (strlit "nb")(strlit "u256_add")(balance_arguments(strlit "r"))
_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word & Value & Shape).
destruct(returning_path_then _ _ _ _ (copied_balance_store_at(strlit "r")) _ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(upper_frame_of_copied_balance sum updated (strlit "r") base word a
Ptr Value Shape Fit Above Write)as Record.
destruct(returning_path_then _ _ _ _ (commit_at(strlit "r")(strlit "recipient")) _ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Return & Reached & _).
pose proof(commit_account_keeps_cell root scope updated committed (strlit "r")(strlit "recipient")a
(path_code root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply return_zero_state in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.

Theorem returning_scoped_move_ether_keeps_cell input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1d.entry_call start root scope ->
returning_transfer_cells_from root scope a ->scratchStart<=w2n a ->
reached root scope move_ether_body s ->
evaluate(move_ether_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(path_code Qz1d.entry_call start Code _ _ Root)as ScopeCode.
destruct(loaded_account_keeps_cell root scope s t _ _ _ ret a
(path_code root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ En Tail)
as(vs & body & ls & rt & flag & out & last & A & L & _ & Pure & AtTest & TestTail & Last & _).
pose proof(path_code root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_lt")eq_refl vs body ls rt
L (set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in * end.
destruct(returning_path_then _ _ _ _ checked_balance_test _ ret eq_refl AtTest TestTail)
as(passed & Test & Continue & _ & Passed).
destruct(returning_path_then _ _ _ _ (copy_local_account(strlit "s")) _ ret eq_refl Passed Continue)
as(copied & Copy & Sub & AtCopy & AtSub).
destruct(initialized_copy_local_account input ctxt initial k (strlit "s")passed copied a D (reached_trans _ _ _ _ _ _ Root AtCopy)
(path_code root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & CopyMem).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtSub Sub)
as(vs1 & b1 & ls1 & rt1 & word & result & post & A1 & L1 & _ & Pure1 & AtStore & StoreTail & End & _).
pose proof(return_bind_width (strlit "nb") quad_shape (strlit "u256_sub") (balance_arguments(strlit "s")) _ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(path_code root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_sub")eq_refl vs1 b1 ls1 rt1
L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in * end.
assert(Ptr:has_word bound(strlit "s")base).
{ unfold bound,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returning_path_then _ _ _ _ (copied_balance_store_at(strlit "s")) _ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(upper_frame_of_copied_balance bound updated (strlit "s") base word a
Ptr Value Shape Fit Above Write)as StoreMem.
destruct(returning_path_then _ _ _ _ (commit_at(strlit "s")(strlit "sender")) _ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Recip & Reached & R).
pose proof(commit_account_keeps_cell root scope updated committed (strlit "s")(strlit "sender")a
(path_code root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(state_frame final)a=memory s a);rewrite Last.
change(memory(state_frame last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(recipient_balance_frame input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),
CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(balance_test_keeps_memory _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.




Import Qz944 Qz45b Qz1a3.

Local Example move_ether_quiet:evm_quiet_fn(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_scoped_move_ether_frame input ctxt initial k site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->
reached Qz1d.entry_call start site caller ->
calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
(reached Qz1d.entry_call start move_ether_body (set_locals ls(dec_clock caller)) ->
returning_transfer_cells_from move_ether_body (set_locals ls(dec_clock caller)) a) ->
scratchStart<=w2n a ->
forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->
finish_or_error outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(path_code _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(quiet_callee caller (strlit "move_ether") args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(evm_free_sound (body,set_locals ls(dec_clock caller)) CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs & Args & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller move_ether_body(set_locals ls(dec_clock caller))).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(returning_scoped_move_ether_keeps_cell input ctxt initial k move_ether_body
(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a
D Code Actual (Summary Actual)Above(reached_root _ _)Run).
Qed.
End Qz1b32.

Module Qz1b33.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz467 Qz2ee Qz1b32 Qz13af Qz13ae Qze5 Qzeaf Qz6cc Qz461 Qz464 Qz45b Qz51 Qz7e Qz31f Qz19d Qz1a3 Qz1d Qz5 Qz3 Qz2f4 Qz942.

Open Scope N_scope.
Local Opaque evaluate.

Definition transfer_log_call_site(p:prog 64):bool:=
match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Definition transfer_earlier_calls:=
let fs:=call_closure 5000 [](Qz942.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition transfer_prologue_summary f:=
prologue_reads f ||bool_decide(f=strlit "move_ether").

Local Example transfer_prefix_checked:
forallb(excluded_entry transfer_log_call_site transfer_earlier_calls)(functions guestAst)=true /\
reached_prefix_check transfer_log_call_site transfer_earlier_calls
(arithmetic_read_only prologue_reads)transfer_prologue_summary prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition prologue_transfer_scopes {F}(start en:state 64 F)a:Prop:=
forall site s args body ls rt,
reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
reached Qz1d.entry_call start(function_body guestFn_move_ether)(set_locals ls(dec_clock s)) ->
returning_transfer_cells_from (function_body guestFn_move_ether)(set_locals ls(dec_clock s))a.

Import Qz1c1.
Definition transfer_call_frame {F}(en:state 64 F)a:=forall site caller args body ls rt,
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,
evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->finish_or_error outcome ->memory t a=memory caller a.

Lemma transfer_scopes_frame input ctxt initial k en a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached Qz1d.entry_call start prologue en ->scratchStart<=w2n a ->
prologue_transfer_scopes start en a ->transfer_call_frame en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(initialized_scoped_move_ether_frame input ctxt initial k p s args b ls sh a D
(evaluate_decls_functions _ guestAst initial D)(reached_trans _ _ _ _ _ _ Pro At)Here Enter
(Sites p s args b ls sh At Here Enter) High).
Qed.

Theorem transfer_prefix_log_cell input ctxt initial k en s site a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start prologue en ->
transfer_call_frame en a ->scratchStart<=w2n a ->
reached prologue en site s ->transfer_log_call_site site=true ->
memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(path_code _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed & Prefix).
refine(reached_prefix_sound transfer_log_call_site transfer_earlier_calls
(arithmetic_read_only prologue_reads)transfer_prologue_summary prologue en
(tracked_word a(memory en a))(tracked_word_frame a(memory en a)) _ _ Closed prologue Prefix
en site s C (reached_root _ _) eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(arithmetic_read_only_sound prologue_reads prologue_reader_sound p Pure u t outcome
(path_code _ _ C _ _ At) Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold transfer_prologue_summary in Summary;apply orb_true_iff in Summary as[Pure|Move].
+ pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(path_code _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(prologue_reader_sound f Pure vs body ls rt Lookup (set_locals ls(dec_clock u))t outcome Cu Run).
+ apply bool_decide_spec in Move;subst f;unfold tracked_word in *.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.







Theorem transfer_preserves_log_fields input ctxt initial k en site s ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start prologue en ->frame_record ev ->fresh_logs_above en ev a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
scratchStart<=w2n a ->reached prologue en site s ->transfer_log_call_site site=true ->
fresh_logs_above s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(fresh_log_fields_memory_frame en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(transfer_prefix_log_cell input ctxt initial k en s site cell D Root
(Transfer cell Later)High Visit Here).
Qed.
End Qz1b33.

Module Qz1b34.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz2f4 Qz46b Qz320 Qz99b Qz942 Qz1b33 Qz2ee Qz19d Qz31f Qz7e Qz5 Qz1a2.

Open Scope N_scope.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=function_body guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).

Local Definition emit_mark(p:prog 64):bool:=
match p with
| DecCall k One f [Var Local amount] (Seq (If _ (panLang.Return _) Skip)
(DecCall log One alloc [Const bytes] _)) =>
bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&
bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&
bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40)
| _=>false
end.

Local Definition append_mark (p:prog 64):bool:=
match p with
| Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
| _=>false
end.

Local Definition bad_emit_site(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>emitting f|_=>false end.

Local Definition prologue_names:=
Eval vm_compute in call_closure 5000 [](Qz942.callees prologue).
Local Definition prologue_names_has f:=existsb(fun n=>bool_decide(n=f))prologue_names.

Local Example append_needs_emit:
forallb(cut_entry emit_mark append_mark prologue_names_has)(functions guestAst)=true /\
before_cut emit_mark append_mark prologue_names_has prologue=true /\
guest_sites emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example append_emit_incoming:
forallb(declaration_origin emit_mark emitting)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent emit_mark(fun _=>false))(fun _=>true)prologue=true /\
emit_mark prologue=false /\
forallb(excluded_entry bad_emit_site prologue_names_has)(functions guestAst)=true /\
excludes_site bad_emit_site prologue_names_has prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Theorem prologue_append_has_reached_emitter {F}(en s:state 64 F) site xs:
code en=guest_table ->reached prologue en site s ->calls_here site(strlit "log_append")xs ->
exists p caller args ls rt,
reached prologue en p caller /\transfer_log_call_site p=true /\
calls_here p emit_name args /\Qz7e.entry_call caller emit_name args emit_body ls rt /\
reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_needs_emit as(Closed & Start & Sites).
assert(Past:before_cut emit_mark append_mark prologue_names_has site=false).
{ destruct site;cbn[append_mark before_cut]in *;try discriminate Target;
rewrite Target;cbn [negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;
repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q & inner & Mark & Prefix & Suffix).
pose proof(reached_selected _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl & Parents & Root & Off & NoBound & Clean).
destruct(reached_incoming emit_mark (fun _=>false) emitting Decl Parents prologue en inner _
Code Root Off Prefix Mark)
as(p & caller & Path & _ & [No|(f & args & ls & rt & Name & Here & Entry & ->)]);
[discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(excluded_reach _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
[reflexivity|discriminate Ordinary].
Qed.

Definition before_emit_append(p:prog 64):bool:=
match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.

Local Example append_parent_checked:
forallb(declaration_origin append_mark(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent append_mark before_emit_append)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent append_mark before_emit_append)(fun _=>true)emit_body=true /\
append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_emit_before_append {F}(en s:state 64 F)site xs:
code en=guest_table ->reached emit_body en site s ->calls_here site(strlit "log_append")xs ->
exists p,reached emit_body en p s /\before_emit_append p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming append_mark before_emit_append (fun _=>false) Decl Parents
emit_body en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[before_emit_append]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold before_emit_append;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End Qz1b34.

Module Qz1b35.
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
Import Qz2f9 Qz123 Qz3 Qz1 Qz2f4 Qz4d Qz4c Qz431 Qz2f0 Qz63 Qz1b34 Qz19d Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz117c Qz1d Qz4b.

Open Scope N_scope.

Local Definition emitter_body:=function_body guestFn_emit_transfer_log.
Definition emitter_payload_suffix:=
match emitter_body with
| DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ suffix)))=>suffix
| _=>Skip
end.
Local Definition emitter_initial_store:prog 64:=Store(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address")).
Local Definition emitter_reserve:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix).
Local Definition emitter_nonzero:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:
emitter_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emitter_nonzero emitter_reserve).
Proof. reflexivity. Qed.

Local Definition before_payload_callee f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero")
||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:
forallb(excluded_entry before_emit_append before_payload_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque emitter_body emitter_payload_suffix evaluate.

Local Lemma emitter_binding_to_mark {F} key sh f args tail(en s:state 64 F) q:
code en=guest_table ->before_payload_callee f=true ->
before_emit_append(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en q s ->before_emit_append q=true ->
exists b ls rt value done_,
Qz7e.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\
child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\
reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(excluded_reach _ _ before_payload_closed body (set_locals ls(dec_clock en)) _ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.

Local Lemma emitter_sequence_to_mark {F} first tail(en s:state 64 F)q:
code en=guest_table ->before_emit_append(Seq first tail)=false ->
excludes_site before_emit_append before_payload_callee first=true ->
reached(Seq first tail)en q s ->before_emit_append q=true ->
exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- pose proof(excluded_reach _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma emitter_guard_no_write {F}(s t:state 64 F):
evaluate(emitter_nonzero,s)=(None,t) ->t=s.
Proof.
intro Run;unfold emitter_nonzero in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
try(destruct(_<=?_)in Run);congruence.
Qed.

Theorem reached_emitter_payload_prefix input ctxt initial k en q s a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1d.entry_call start emitter_body en ->
scratchStart<=w2n a ->reached emitter_body en q s ->before_emit_append q=true ->
exists entry log,
reached Qz1d.entry_call start emitter_payload_suffix entry /\
reached emitter_payload_suffix entry q s /\
has_word entry(strlit "log")log /\w2n log+40<=scratchStart /\
memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(path_code _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(emitter_binding_to_mark (strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emitter_nonzero emitter_reserve)en s q Ce eq_refl eq_refl Within Mark)
as(b & ls & rt & value & tested & TestEntry & Test & Step & Rest).
pose proof TestEntry as(vs & Args & Lookup & Tick);rewrite Ce in Lookup.
pose proof(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero")eq_refl vs b ls rt
Lookup (set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in * end.
assert(Cguard:code guard_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(emitter_sequence_to_mark emitter_nonzero emitter_reserve guard_entry s q Cguard eq_refl eq_refl Rest Mark)
as(mid & Guard & Reserve).
assert(AtReserve:reached Qz1d.entry_call start emitter_reserve mid).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(path_code _ _ Code _ _ AtReserve)as Cm.
destruct(initialized_allocation_room input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix)mid D AtReserve)as(hp & Ptr & _ & Upper & _).
destruct(emitter_binding_to_mark (strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix)mid s q Cm eq_refl eq_refl Reserve Mark)
as(body & sl & sh & v & allocated & AllocEntry & Allocation & AllocStep & Body).
pose proof AllocEntry as(values & Operands & L & Clock);injection Operands as <-.
rewrite Cm in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(heap_next hp(n2w 40)))in Room.
change(w2n(heap_next hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in * end.
assert(Cstore:code first_store=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(emitter_sequence_to_mark emitter_initial_store emitter_payload_suffix first_store s q Cstore eq_refl eq_refl Body Mark)
as(entry & StoreRun & Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached Qz1d.entry_call start emitter_initial_store first_store)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:global_word first_store(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ AtWord).
change(global_word initial(strlit "vm_system_address")).
refine(install_word _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:has_word first_store(strlit "log")hp).
{ unfold first_store,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(stored_word first_store entry (increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address
(increment_eval first_store _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(emitter_guard_no_write _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.

Import Qz13ae Qz13af Qze5 Qz1b33 Qz2ee.

Theorem transfer_append_from_log_fields input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1d.entry_call start prologue en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
(forall entry log p s cell,
reached Qz1d.entry_call start emitter_payload_suffix entry ->
has_word entry(strlit "log")log ->w2n log+40<=scratchStart ->
scratchStart<=w2n cell ->reached emitter_payload_suffix entry p s ->
before_emit_append p=true ->memory s cell=memory entry cell) ->
forall site s xs,reached prologue en site s ->calls_here site(strlit "log_append")xs ->
fresh_logs_above s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(path_code _ _ Code _ _ Root)as Ce.
destruct(prologue_append_has_reached_emitter en s site xs Ce Visit Append)
as(p & caller & args & ls & rt & AtCall & MarkCall & Here & Enter & Inside).
pose proof(transfer_preserves_log_fields input ctxt initial k en p caller ev a
D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(fresh_log_fields_memory_frame caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in *.
assert(Centered:code entered=guest_table)by exact(path_code prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller emitter_body entered).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(reached_emit_before_append entered s site xs Centered Inside Append)as(q & Before & Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(reached_emitter_payload_prefix input ctxt initial k entered q s cell
D Code Actual High Before Mark)as(t & log & Start & Path & Log & Fit & Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.







Import Qz2a0.

Local Definition unexpected_emitter_append p:=
before_emit_append p &&negb(before_call "log_append" p).

Local Example emitter_append_form_checked:
forallb(excluded_entry unexpected_emitter_append (fun _=>true))(functions guestAst)=true /\
excludes_site unexpected_emitter_append (fun _=>true)emitter_payload_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem emitter_payload_append_is_plain {F}(en s:state 64 F)p:
code en=guest_table ->reached emitter_payload_suffix en p s ->
before_emit_append p=true ->before_call "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed & Safe).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold unexpected_emitter_append in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End Qz1b35.

Module Qz1b36.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1242 Qz124f Qz1250 Qz16b4 Qz16b9 Qz16b7 Qz16b3 Qz976 Qz5e5 Qz16b8 Qz944 Qz942 Qz945 Qz51 Qz50 Qz123 Qz117c Qz319 Qz7e Qz31f Qz19d Qz1a3 Qz1d Qz5 Qz3 Qz2b8 Qz2f4 Qz943 Qzee1 Qz100d Qz1247 Qzfcc SiteEm Qz2b7 Qz101c Qz2f0 Qz63 Qzc2c Qz8c Qz4d Qz4c Qz2cb Qz1 Qz4b Qz2f9 Qz93e.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=function_body guestFn_emit_transfer_log.
Local Definition emit_guard:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))
(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition initial_log_store:prog 64:=
Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition emit_suffix:=
match emit_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition allocate_log:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq initial_log_store emit_suffix).
Local Example emit_lexical_path:
emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emit_guard allocate_log).
Proof. reflexivity. Qed.

Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition emit_wreq f args :=
if bool_decide(f=strlit "log_append") then Some[]
else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition log_shape:senv:=[(strlit "log",One)].
Local Definition log_room:renv:=[(strlit "log",40)].
Local Definition emit_reachable:=
let fs:=call_closure 5000 [] [emit_name]in fun f=>memb f fs.
Local Definition bad_handler p:=negb(handler_resumes p).
Local Definition active_store(p:prog 64):bool:=
match p with Store dst _=>match ev_offset dst with Some _=>true|_=>false end|_=>false end.

Local Example emit_checked:
chk summarized emit_wreq no_span ordinary [] log_shape log_room [] emit_suffix=true /\
forallb(fun f=>memb f emit_calls)(Qz1247.callees emit_suffix)=true /\
forallb(fun p=>negb(active_store p))(Qz1247.subs emit_suffix)=true /\
excludes_site bad_handler emit_reachable emit_suffix=true /\
checked_writes emit_suffix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example emit_handlers_checked:
forallb(excluded_entry bad_handler emit_reachable)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_quiet:evm_quiet_fn emit_name=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_decl:
FLOOKUP guest_table emit_name=
Some([(strlit "sender",One);(strlit "recipient",One);
(strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [emit_reachable].
Local Opaque guest_table emit_body emit_suffix.

Local Lemma all_summarized_lexical {F}(en:state 64 F)b entry p s:
act summarized emit_suffix en b entry p s ->lreach emit_suffix en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.

Local Lemma transfer_log_suffix_site_frames input ctxt initial k scope origin en base a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s, reached emit_suffix en p s ->handler_resumes p=true) /\
(forall p s,lreach emit_suffix en p s ->local_store_frame a p s) /\
(forall p s f actual bd als art,lreach emit_suffix en p s ->
calls_here p f actual ->f<>strlit "log_append" ->
Qz7e.entry_call s f actual bd als art ->
invocation_cell_post a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,
lreach emit_suffix en(DecCall key sh(strlit "alloc")es tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(initialized_allocation_room input ctxt initial k key sh es tail s Decls
(reached_trans _ _ _ _ _ _ Parent(reached_trans _ _ _ _ _ _ Actual(lreach_reached _ _ _ _ At))))
as(hp & Ptr & _ & Upper & _);exists hp;auto. }
destruct emit_checked as(Syntax & Names & NoActive & Handlers & Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
assert(Globals:forall p s,lreach emit_suffix en p s ->okG scratchStart [] s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach emit_suffix en p s ->
exists se env ix,chk summarized emit_wreq no_span ordinary [] se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(chk_sound summarized emit_wreq no_span ordinary [] scratchStart emit_suffix en
Code Hd(N.le_refl _)Alloc Globals log_shape log_room [] p s Syntax
ltac:(intros key size ptr [Eq|Bad] Read;[|contradiction];
injection Eq as <- <-;unfold has_word in Base;rewrite Base in Read;
injection Read as <-;exact Span)(okIx_nil en)
ltac:(intros key shape Eq;unfold log_shape in Eq;cbn[sget]in Eq;
destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;
subst key;injection Eq as <-;exists(ValWord base);exact(conj Base eq_refl))
At). }
split.
{ intros p s At.
pose proof(excluded_reach _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct p;try exact Logic.I.
+ intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _
(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:ev_offset e=None).
{ cbn[active_store]in Off;destruct(ev_offset e);congruence. }
apply misses_below;exact(N.le_trans _ _ _
(store_site summarized emit_wreq no_span ordinary [] scratchStart se env ix e e0
s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(byte_site summarized emit_wreq no_span ordinary [] scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(lreach_code emit_suffix en p s Code Lex)as Cs.
pose proof(memb_in _ _
(proj1(forallb_forall _ _)Names f(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct(wcall_site summarized emit_wreq no_span ordinary [] scratchStart env ix f actual s Hd
(callok_of summarized emit_wreq no_span ordinary [] se env ix p f actual Valid Called)
eq_refl Room Indices(Globals _ _ Lex))as(rs & Need & Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ intros outcome last Eval _;exact(heap_helper_keeps_cell s last (strlit "alloc")
actual bd als art outcome Cs eq_refl Enter Eval a).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_memcpy_stores s actual bd als art scratchStart rs Cs Enter
Need Fits scratch_word a Above).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_memzero_stores s actual bd als art scratchStart rs Cs Enter
Need Fits scratch_word a Above).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_scalar_writer_stores s (strlit "u256_to_be32") actual bd als art
scratchStart rs ltac:(cbn[scalar_writer_names map In];auto) Cs Enter
Need Fits(N.le_refl _)Hd a Above).
+ contradiction Apart;reflexivity.
Qed.

Local Lemma transfer_log_suffix_keeps_high input ctxt initial k scope origin en t base ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
calls_here p(strlit "log_append")actual ->code s=guest_table ->
Qz7e.entry_call s(strlit "log_append")actual bd als art ->
invocation_cell_post a s bd als) ->
evaluate(emit_suffix,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(transfer_log_suffix_site_frames input ctxt initial k scope origin en base a
Decls Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
refine(activation_keeps_cell summarized emit_suffix en a Code
(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(all_summarized_lexical en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(all_summarized_lexical en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+ exact(Log p s actual bd als art(reached_trans _ _ _ _ _ _ Actual(lreach_reached _ _ _ _ Lex))
Called (lreach_code emit_suffix en p s Code Lex)Enter).
+ exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.

Local Lemma emit_guard_keeps_memory {F}(s t:state 64 F)r:
evaluate(emit_guard,s)=(r,t) ->memory t=memory s.
Proof.
unfold emit_guard;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= _ <-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];
try destruct(_<=?_);intros[= _ <-];reflexivity.
Qed.

Theorem initialized_transfer_log_frame input ctxt initial k scope origin site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)scope origin ->
reached scope origin site caller ->
calls_here site emit_name args ->code caller=guest_table ->
Qz7e.entry_call caller emit_name args body ls rt ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
calls_here p(strlit "log_append")actual ->code s=guest_table ->
Qz7e.entry_call s(strlit "log_append")actual bd als art ->
invocation_cell_post a s bd als) ->
invocation_cell_post a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(quiet_call_finishes_as_return caller t emit_name args body ls rt r
Code emit_quiet Entry Run Flow)as(ret & ->).
pose proof Entry as(vs & Operands & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in *.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Actual Run)
as(values & body & als & art & test & z & finish & Args & Look & _ & Pure & Rest & Tail & LastFrame & _).
change(memory(state_frame t)a=memory caller a);rewrite LastFrame.
change(code en=guest_table)in Code.
rewrite Code in Look.
pose proof(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero") eq_refl values
body als art Look (set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(emit_guard,guard_entry))as[[outcome|] mid]eqn:Guard.
{ injection Tail as _ <-;change(memory mid a=memory caller a).
rewrite(emit_guard_keeps_memory guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin allocate_log mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)
(eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin
(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq initial_log_store emit_suffix))mid)in AtAlloc.
destruct(initialized_allocation_room input ctxt initial k (strlit "log")One[Const(n2w 40)]
(Seq initial_log_store emit_suffix)mid Decls(reached_trans _ _ _ _ _ _ Parent AtAlloc))as(hp & Ptr & _ & Upper & _).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)
as(xs & b & sl & sh & value & alloc & after & Aa & Ll & _ & Allocation & AtStore & Body & AfterFrame & _).
change(memory(state_frame finish)a=memory caller a);rewrite AfterFrame.
injection Aa as <-.
rewrite Cm in Ll.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Ll)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(heap_next hp(n2w 40)))in Room.
change(w2n(heap_next hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in * end.
destruct(seq_return_after _ _ _ _ _
(fun s t value E=>Qz93e.no_return_sound(initial_log_store,s)eq_refl _ _ E value eq_refl)Body)
as(next & StoreRun & End).
assert(AtWord:reached scope origin initial_log_store allocated)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:global_word allocated(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Parent AtWord));change(global_word initial(strlit "vm_system_address")).
refine(install_word _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:has_word allocated(strlit "log")hp).
{ unfold allocated,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin emit_suffix next)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(stored_word allocated next (Op asm.Add[Var Local(strlit "log");Const(n2w 0)])
(Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address
(increment_eval allocated _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:has_word next(strlit "log")hp).
{ unfold has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(transfer_log_suffix_keeps_high input ctxt initial k scope origin next after hp ret a Decls
Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(emit_guard_keeps_memory guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.

Import Qzb19 Qz1b31 Qz2a0.

Local Definition append_mark:=before_call "log_append".
Local Definition append_prefix_entry f:=bool_decide(f=strlit "alloc").
Local Definition append_prefix_atom(p:prog 64):bool:=
match p with
|Store _ _=>true
|Call(Some(None,None)) f _=>negb(bool_decide(f=strlit "log_append"))
|_=>false end.

Local Definition append_prefix_calls:=
let fs:=call_closure 5000 [](Qz1247.callees emit_suffix)in fun f=>memb f fs.

Local Example emit_append_prefix_checked:
forallb(excluded_entry append_mark append_prefix_calls)(functions guestAst)=true /\
checked_spine append_mark append_prefix_calls emit_suffix=true /\
lexical_spine_frame_check append_mark append_prefix_atom append_prefix_entry emit_suffix=true.
Proof.
Local Transparent emit_suffix.
vm_compute;repeat split;reflexivity.
Qed.

Local Lemma emit_suffix_prefix_keeps_cell input ctxt initial k scope origin en base a p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->reached emit_suffix en p s ->append_mark p=true ->
memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed & Path & Checked).
destruct(transfer_log_suffix_site_frames input ctxt initial k scope origin en base a
D Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
pose proof(spine_caller_path append_mark append_prefix_calls Closed emit_suffix Path en s p Code At Mark)as Steps.
refine(lexical_spine_keeps_cell append_mark append_prefix_atom append_prefix_entry
emit_suffix en a _ _ emit_suffix en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[append_prefix_atom]in Atomic;try discriminate Atomic.
+ exact(resumable_memory_step a (Store e e0)u eq_refl eq_refl (Stores _ _ Visit)
ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)
None t Run Logic.I).
+ destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(resumable_memory_step a (Call(Some(None,None))m l)u eq_refl eq_refl
(Stores _ _ Visit) _ _ None t Run Logic.I).
* intros q v Edge;inversion Edge.
* intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here
ltac:(destruct Here as[-> _];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)
Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _ (strlit "alloc")args bd ls rt Visit (conj eq_refl eq_refl)
ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.

Import Qz1b35 Qz1b33 Qz13af Qz2ee Qze5 Qz13ae.

Theorem transfer_append_layout input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1d.entry_call start prologue en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
forall site s xs,reached prologue en site s ->calls_here site(strlit "log_append")xs ->
fresh_logs_above s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(transfer_append_from_log_fields input ctxt initial k en ev a
D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(path_code _ _ Code _ _ Visit)as Ce.
pose proof(emitter_payload_append_is_plain entry s p Ce Path Mark)as Append.
assert(Suffix:emitter_payload_suffix=emit_suffix)by reflexivity.
rewrite Suffix in Visit,Path.
exact(emit_suffix_prefix_keeps_cell input ctxt initial k Qz1d.entry_call start entry log cell p s
D (reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End Qz1b36.

Module Qz1b37.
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
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz123d Qz17bc Qz1019 Qz100c Qz100a Qz101c Qzfb8 Qz2a0 Qz8d9 Qz2a5 Qz337.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A bound call that continues normally or returns: the callee returned and the continuation ran from the bound state. *)
Lemma dcall_ret {F} k sh f args p(s t:state 64 F) r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->
exists b ls rt v u z,Qz7e.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z /\globals t=globals z /\code t=code z /\
(forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];
try solve[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as <- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k);
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma loc_addr {F}(s:state 64 F) k p off:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma loc_load {F}(s:state 64 F) k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->gas_cell s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(load_scalar_word _ _ _ _(loc_addr s k p off P)E)as(x & -> & M).
change(gas_cell s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
(* A word store to a local base plus offset keeps every other word. *)
Lemma loc_store {F} k off ve(s t:state 64 F) r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->
FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(loc_addr s k p off P)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(misses_words_sound _ _ _ _ _ _ Mi M).
Qed.
(* lst_push keeps every word below the heap pointer that misses its 24-byte list header: a grown buffer is a fresh alloc block. *)
Theorem lst_push_keep {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64) ret:code s=guest_table ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
unfold function_body in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(loc_load _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite setv_other by discriminate;exact Ll).
pose proof(loc_load _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !setv_other by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !setv_other by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(setv_here _ _ _).
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(alloc_dest_region x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp & -> & Fl & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za bytes(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite setv_other by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw /\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n || idtac;unfold word_mul;rewrite ?w2n_n2w;
rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:memcpy_avoids m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);
Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as <-;cbn in A3;injection A3 as <-.
destruct Bfit as(B1 & B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in *;rewrite Dw in *.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(mc_keep m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
destruct(loc_store _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(vw_local _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))
as(_ & M4 & L4 & G4 & C4).
destruct(loc_store _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)
ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 16 ltac:(lia)))
as(_ & M5 & L5 & G5 & C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw & Cw & Llw & Lnw & Lew).
destruct(seq_some _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];
[destruct(loc_store _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(loc_store _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;exact Mw.
Qed.
Lemma mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma bytes_w2n(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite mul_small;rewrite(mul_small ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma add2_eval {F}(s:state 64 F) e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->
exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as <-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F) v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as <- <-;split;reflexivity.
Qed.
(* lst_push returns base+n*esz, where base is the old buffer (and n<cap) or a fresh block at or above the heap pointer;
   the heap pointer only grows. *)
Theorem lst_push_out {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64) ret:code s=guest_table ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->
heap_grown t hp /\exists base,ret=ValWord(base+nw*ew)%w /\
((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n heap_limit)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->heap_grown x hp)
by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F) r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)
by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_ & ->)|(_ & d0 & v0 & m0 & _ & _ & _ & ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!frame_slot_offset in Eq by lia;lia. }
unfold function_body in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(loc_load _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite setv_other by discriminate;exact Ll).
pose proof(loc_load _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !setv_other by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !setv_other by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(setv_here _ _ _).
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:heap_grown w hp /\code w=guest_table /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\
exists base,gas_cell w lw 0=panSem.Word base /\((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n heap_limit))).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw <+ cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(alloc_dest_region x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp & -> & Fl & Bd).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za bytes(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & Pq & Room & Upper & _ & Mza & Gza) end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as <-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite setv_other by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cm1 in Lkm.
pose proof(preserves_key_sound(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(loc_addr m3 _ lw 0 Ll3)in D1;injection D1 as <-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as <-.
destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|(_ & d2 & v2 & mm2 & D2 & V2 & M2 & ->)];[discriminate Q|].
rewrite(loc_addr(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as <-.
split.
- exists(heap_next hp bytes);split;[|split;[unfold heap_next;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];
change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));cbn[globals set_locals];
rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1 || (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+ unfold gas_cell;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(misses_words_sound _ _ _ _ _ _ Mi M2).
exact(store_one _ _ _ _ _ M1).
+ right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(bytes_w2n ew cw Sfit).
change scratchStart with(w2n heap_limit)in Bd;lia. }
destruct Inv as((h1 & H1 & A1 & L1 & U1) & Cw & Llw & Lnw & Lew & base & Cb & Base).
destruct(seq_some _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(loc_addr w _ lw 8 Llw)in D1;injection D1 as <-.
destruct(return_value _ _ _ _ Er)as(Rv & Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(add2_eval _ _ _ _ Rv)as(w1 & w2 & E1 & E2 & ->).
destruct(load_scalar_word _ _ _ _(loc_addr(set_memory mm1 w)_ lw 0 Llw)E1)as(x & Ex & Mx);injection Ex as <-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(misses_words_sound _ _ _ _ _ _ Mi M1)in Mx.
change(gas_cell w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as <-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as <-.
reflexivity.
Qed.
Import Qz1733 Qz177c Qz177b Qz196b Qzd6c Qz260 Qzd57 Qz2f5 Qz100e Qz67b Qz162.
Definition logapp_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).


Theorem log_append_footprint {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64) ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->gas_cell s ew 88=panSem.Word lw ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp & lsp & rtp & v & u & z & Enp & Ebp & Ecn & Mt & Gt & Ct & _).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs & A & _).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(loc_load s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(entry_locals s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(lst_push_out en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop & Pu & As & Lo & Hi) & base & -> & Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(seq_some _ _ _ _ _ Ecn)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & dst & vv & mm & D & V & Mm & ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite setv_here in D;injection D as <-.
cbn[eval]in V;unfold m in V;rewrite setv_other in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as <-.
destruct(return_value _ _ _ _ Er)as(_ & Gr).
assert(Pt:heap_ptr_at t stop).
{ unfold heap_ptr_at;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(lst_push_keep en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe
ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite mul_small;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> & Lt)|(Lb & Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n heap_limit)with scratchStart in Ub;change scratchStart with 2952790016 in *.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(return_mem _ _ _ _ Er)as(Mr & _);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(misses_words_sound _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.

(* log_append keeps rollback_live, given that the frame's log list header and current buffer miss the witness footprint. *)
End Qz1b37.

Module Qz1b38.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1b37 Qz1914 Qz18a4 Qz2f5 Qz13e7 Qz4b Qz162 Qz17 Qz1d Qz5 Qz3 Qzdb Qze5.
Open Scope N_scope.

Definition log_registered_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key logapp_allow)(functions guestAst) &&
Qz2f5.keeps_key key logapp_allow(function_body guestFn_log_append))log_registered_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_log_append {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->
gas_cell s ew 88=panSem.Word lw ->gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
(forall a,watch a ->w2n a+8<=w2n hp) ->
(forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(log_append_footprint s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)
as(stop & P & A & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(registered_read_frame s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
M Reg H P A Grow _ Dom Byte _).
+ intros key In;pose proof(proj1(forallb_forall _ _) checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qz2f5.run_keeps_key key logapp_allow Closed(_,s)(proj1 M)Check _ _ Run).
+ intros a R;destruct(Apart a(or_introl R))as(X & Y);exact(Keep a (registered_read_below s bs tx msg dir hp owns a R) X Y).
- intros a W;destruct(Apart a(or_intror W))as(X & Y);exact(Keep a (Below a W) X Y).
Qed.
End Qz1b38.

Module Qz1b39.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15bf Qz15c4 Qz1434 Qz9fd Qzd65 Qzd6c Qz67b Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz162 Qz39b Qz1914 Qz18a4 Qz2f5 Qz13e7 Qz4b Qz17 Qz1d Qz5 Qz3 Qzdb Qze5.
Open Scope N_scope.

Definition union_registered_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qz2f5.entry_ok key union_member)(functions guestAst) &&
Qz2f5.keeps_key key union_member(function_body guestFn_htab_union_into))union_registered_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_child_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_htab_union_into)s ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
instance_ready s hp dst ->reusable_instance_group s hp regions(pre++dst::post) ->
(forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
exists b len,other_segments regions(pre++post)b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(mixed_ordered_union initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)
as(stop & arrays & P & Al & Grow & _ & _ & _ & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b & len & Seg & Word);exact(Frame b len a Seg Word). }
split.
- refine(registered_read_frame s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
Ms Reg H P Al Grow _ Dom Byte (fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _) checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qz2f5.run_keeps_key key union_member Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End Qz1b39.

Module Qz1b3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Open Scope N_scope.
Import Qz1959 Qz18a9 Qz18a4 Qz1912 Qz195a Qz50 Qz2ff Qz9ff Qz45f Qz1.
Local Abbreviation success:= (function_body guestFn_incorporate_child_on_success).
Definition collection_writer f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition success_writer f:=bool_decide(f=strlit "incorporate_child_on_error") ||collection_writer f.
Local Example success_layout_checked:
ep_bodyof(strlit "incorporate_child_on_success")=success /\
evm_quiet_fn(strlit "incorporate_child_on_success")=true /\leaves_active(strlit "incorporate_child_on_success")=true /\
ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true /\
checked_frame_control frame_write success_writer success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition collection_writer_sites(en:state 64 F) lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->calls_here q f args ->collection_writer f=true ->
Qz7e.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem registered_success_merge(x z:state 64 F) args p ls rt r ev lower:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child x ev ->frame_record ev ->Qz7e.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
let call:=set_locals ls(dec_clock x)in collection_writer_sites call lower ->
evaluate(p,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name & Quiet & Active & Fits & Checked).
pose proof(ep_entry_body x _ args p ls rt (proj1 M) Enter)as Name';rewrite Name in Name';subst p.
destruct(quiet_call_finishes_as_return x z _ args success ls rt r(proj1 M) Quiet Enter Run Flow)as(rv & ->).
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->P a ->P b).
{ intros a b E (R & W);split;[exact(registered_message_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->active_child u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ (proj1 M) Enter Active)as Keep.
exact(eq_trans(proj2(reached_keeps_key _ _ Closed success en _ _ (proj1 M) Keep (lreach_reached _ _ _ _ At))) Ev). }
assert(Carry:forall u v,step u v ->P(state_frame u) ->P(state_frame v)).
{ intros u v Change At;destruct(Move (state_frame u) u eq_refl At)as(R & W).
destruct(Change R)as(Post & Words);apply(Move v (state_frame v) eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move (state_frame z) z eq_refl).
refine(checked_lexical_frame_control success en P(proj1 M) frame_write success_writer _ _ success Checked en z _ (lr0 _ _) Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(lreach_reached _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(state_frame(set_locals locals(dec_clock u))) ->P(state_frame t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+ apply bool_decide_spec in Error;subst f.
refine(scratch_registered_step body (set_locals locals(dec_clock u)) t (Some(panSem.Return v)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(finish_helper_frame u t (strlit "incorporate_child_on_error") actual body locals sh _ ev eq_refl Mu (EvAt q u At) Fr E Body Logic.I).
+ refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(reached_return_time _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M (lreach_reached _ _ _ _ At))as Mu.
refine(scratch_registered_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+ intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
+ intros a Low;destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[reflexivity|].
refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval u e k ev dst Off (EvAt _ u At) Dst).
apply(frame_words_miss ev a (w2n k)(flatten val) Fr).
* rewrite <-LENGTH_length;exact(lexical_ev_store_fits success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits
(Qz13ac.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
* left;destruct Fr;lia.
- apply(Move en (state_frame en) eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End Qz1b3a.

Module Qz1b3b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1961 Qz1b38 Qz1b39 Qz1914 Qz1b3a Qz18a4 Qzd6c Qz9fd Qz67b Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz31f Qz100d Qz1 Qz12c7 Qzdb Qze5 Qz4b Qz39b Qz162 Qz3.
Open Scope N_scope.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition append_layout(s:state 64 F) hp:=
exists ew lw bw nw cw lg,has_word s(strlit "e")ew /\has_word s(strlit "log")lg /\gas_cell s ew 88=panSem.Word lw /\
gas_cell s lw 0=panSem.Word bw /\gas_cell s lw 8=panSem.Word nw /\gas_cell s lw 16=panSem.Word cw /\
w2n lw+24<dimword 64 /\w2n nw<=w2n cw /\8*(2*w2n cw)+32<dimword 64 /\w2n bw+8*w2n cw<dimword 64 /\
(forall a,watch a ->w2n a+8<=w2n hp) /\
forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition vacant_union(s:state 64 F):=exists src,has_word s(strlit "src")src /\gas_cell s src 24=panSem.Word(n2w 0).
Definition union_layout(s:state 64 F) hp:=
exists regions pre dst post src,has_word s(strlit "src")(table_address src) /\has_word s(strlit "dst")(table_address dst) /\
List.In src(pre++post) /\table_bytes src=table_bytes dst /\List.NoDup(map table_address(pre++dst::post)) /\
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
instance_ready s hp dst /\reusable_instance_group s hp regions(pre++dst::post) /\
forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
exists b len,other_segments regions(pre++post)b len /\contained_word b len a.
Definition collection_layouts(en:state 64 F) lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->calls_here q f args ->collection_writer f=true ->
Qz7e.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,heap_ptr_at call hp ->
if bool_decide(f=strlit "log_append") then append_layout call hp else (~vacant_union call ->union_layout call hp).
Local Example collection_bodies:ep_bodyof(strlit "log_append")=function_body guestFn_log_append /\
ep_bodyof(strlit "htab_union_into")=function_body guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem collection_sites_from_layout initial en lower:
mapped initial ->reached Qz1d.entry_call initial success en ->collection_layouts en lower ->
collection_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(lreach_reached _ _ _ _ At)as Visit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(ep_entry_body x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp & os & fs & warm & H & A & Lim & _).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold collection_writer in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew & lw & bw & nw & cw & lg & E & G & C88 & C0 & C8 & C16 & Fit & Ncap & Sfit & Bfit & Below & Apart).
exact(registered_log_append call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch
ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(vacant_union call))as[(src & Name & Count)|Nonempty].
+ destruct(empty_union_state call fin src rv Name Count Run)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros;now rewrite Mem].
refine(registered_read_frame call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp
Mx Reg H _ A (conj(N.le_refl _)Lim) _ Dom Byte _).
* unfold heap_ptr_at;now rewrite Gl.
* intros;now rewrite Gl.
* intros;now rewrite Mem.
+ specialize(L Nonempty);destruct L as(regions & pre & dst & post & src & S & D & In & Width & ND & Fit & Ready & Group & Cover).
refine(registered_child_union initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp
regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(reached_trans _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End Qz1b3b.

Module Qz1b3c.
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
Import Qz95b Qz8c Qz17 Qz63 Qz3c.

Import Qz10a8 Qz14c7 Qz10a7 Qz162 Qz4b Qz46 Qz2af Qz965 Qz39b Qz2a6 Qz159.
Import alignment.
Import Parameters.
Definition frame_log_storage {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=
exists data n cap,heap_ptr_at s hp /\w2n hp<=scratchStart /\vector_words s l data n cap /\
0<cap /\n<=cap /\scratchStart<=w2n l /\w2n l+24<=w2n ev /\w2n data+8*cap<=w2n l /\
(forall a,P a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).


Theorem push_frame_log_storage {F}(s z t:state 64 F) ev l hp P key e rv value:
mapped s ->w2n ev<=scratchEnd ->frame_log_storage s ev l hp P ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
exists stop,frame_log_storage t ev l stop P /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\
forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound (data & n & cap & Heap & Limit & (B & Len & K) & Pos & Size & Lower & Header & End & Sep) Run.
change scratchStart with (w2n heap_limit)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:returning_log_slot s l R).
{ apply(log_slot_from_layout s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a [Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;
first[rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia)|rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side [(off & In & Eq)|(Over & Before)].
+ destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);
destruct Side as[Old|High];try specialize(Sep a Old);lia.
+ destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
set(stop:=if n<?cap then hp else heap_next hp(n2w(8*cap*2)))in *;injection Value as <-.
intros writer Val Write;destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n<capacity /\w2n base+8*capacity<=w2n l /\w2n hp<=w2n stop<=w2n heap_limit).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n heap_limit)with 2952790016 in *;lia|split].
+ destruct New as(B' & N' & K');unfold vector_words,gas_cell in *;split;[|split];rewrite Keep;try assumption;
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt ev);lia);lia.
+ split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End Qz1b3c.

Module Qz1b3d.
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
Import Qz95b Qz8c Qz17 Qz63 Qz3c.
Import Qz1b3c Qz46.
Import Parameters.
Import alignment.
Theorem append_frame_log {F}(s t:state 64 F) ev log l hp rv P:
mapped s ->w2n ev+280<=scratchEnd ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->frame_log_storage s ev l hp P ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,frame_log_storage t ev l stop P /\gas_cell t ev 88=panSem.Word l /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=guest_table)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(push_frame_log_storage s z u ev l hp P (strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia) Layout Call Val Put)as(stop & Next & Span & Align & Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(gas_cell u ev 88=panSem.Word l);unfold gas_cell;rewrite Keep;[exact List|right;rewrite frame_slot_offset by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1b3d.

Module Qz1b3e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1b3c Qz46 Qze5 Qz17 Qzdb Qz1 Qz3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1ae7 Qz1adc Qz1ae6 Qz1ada Qz39b Qz10a8 Qz479 Qzd8a Qz2bc Qz162 Qz4b.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem frame_storage_merge_extra {F}(s:state 64 F)parent l hp(P X:footprint):
(forall a,X a ->w2n parent<=w2n a) ->
frame_record parent ->gas_cell s parent 88=panSem.Word l ->frame_log_storage s parent l hp P ->
owned_merge_log s parent(fun a=>P a \/X a).
Proof.
intros Extra (_ & Roof & _) Slot (data & n & cap & Heap & Limit & Words & Pos & Fit & Floor & Head & End & Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i & [<-|[<-|[<-|[]]]] & ->)|(Lo & Hi)];rewrite ?frame_slot_offset in Band by lia;lia.
Qed.
End Qz1b3e.

Module Qz1b3f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1961 Qz1b38 Qz1b39 Qz1914 Qz1b3a Qz18a4 Qzd6c Qz9fd Qz67b Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz31f Qz100d Qz1 Qz12c7 Qzdb Qze5 Qz4b Qz39b Qz162 Qz3.
Open Scope N_scope.
Import Qz1914 Qz1ad8 Qz72 Qz172 Qzd8a Qz2bc Qz2f5 Qz1b37.
Import Qz1b3e Qz1ae7 Qz1ae6 Qz479 Qz46 Qz2f4 Qz1b3b.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz2f5.entry_ok key merge_allow)(functions guestAst) &&
Qz2f5.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Definition child_argument(xs:list(exp 64)):=match xs with [Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition other_child_argument(p:prog 64):=match p with
| Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(child_argument xs)
| _=>false end.
Local Example child_arguments_checked:
forallb(excluded_entry other_child_argument(fun _=>true))(functions guestAst)=true /\
excludes_site other_child_argument(fun _=>true) Qz1d.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_success_body {F}(initial x:state 64 F)site args p ls rt:
mapped initial ->reached Qz1d.entry_call initial site x ->calls_here site(strlit "incorporate_child_on_success") args ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
reached incorporate_success_call x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(excluded_reach _ _ (proj1 child_arguments_checked) _ _ _ _ (proj1 M)(proj2 child_arguments_checked) R)as Check.
assert(Yes:child_argument args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_child_argument]in Check;destruct(child_argument args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e [|u tl]];try discriminate Yes;destruct e;try discriminate Yes;
destruct v;try discriminate Yes;cbn[child_argument]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=registered_read_cell en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition live_merge_input:=(exists l,gas_cell en parent 88=panSem.Word l /\Qz1b3c.frame_log_storage en parent l hp reads) /\repayment_union_sites s(fun a=>reads a \/fields a).
Theorem registered_live_merge t child rv pl rows n bo arr log buf ws floor fence first packet bytes:
mapped s ->reached incorporate_success_call s success en ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->active_child en parent ->has_word en(strlit "child")child ->
heap_ptr_at s hp ->heap_ptr_at en hp ->live_merge_input ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
evaluate(success,en)=(Some(panSem.Return rv),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall a,watch a ->memory t a=memory en a) /\gas_cell t parent 216=gas_cell en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H ((l & Field & Storage) & Union) Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a [->| ->];rewrite frame_slot_offset by lia;lia. }
pose proof(frame_storage_merge_extra en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data & count & cap & _ & Lim & _ & _ & _ & _ & _ & _ & Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i [64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,frame_slot_offset in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in *;tauto|apply Off;cbn;tauto]. }
pose proof(success_body_owned_log_frame s en t parent child hp rv (fun a=>reads a \/fields a)
M R Fr Gap Ev Evc Ch Ps Lim (fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end)
(or_intror(or_introl eq_refl)) Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h & os & fs & ws0 & Ptr & A & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(checked_success_heap_growth success en t hp _ (proj1 body_checks) Me H A Lim Run Logic.I)as(top & End & Al & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _ (or_intror(or_intror eq_refl))))].
refine(registered_read_frame en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top
Me Reg H End Al Grow _ Dom Byte (fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz2f5.run_keeps_key key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Qz1b3f.

Module Qz1b40.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1b38 Qz1b39 Qz1914 Qz1b3a Qz18a4 Qzd6c Qz9fd Qz67b Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz31f Qz100d Qz1 Qz12c7 Qzdb Qze5 Qz4b Qz39b Qz162 Qz3.
Open Scope N_scope.
Import lemmas.
Import Qz1b3b Qz1b3c Qz965 Qz2af Qz46 Qz2a6 Qz10a8.
Import Qz13ae Qz1b3d Qz1adb Qz1b3f Qz1ae6.
Import Qz1aea.
Lemma fresh_scratch_log_vector {F}(s:state 64 F)parent cursor:
scratchStart<=w2n cursor ->fresh_logs_above s parent cursor ->scratch_log_vector_from s parent (w2n cursor+1).
Proof.
intros Low(l & data & Start & Span & End & Slot & D & N & C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C)) _));repeat split;lia.
Qed.
Lemma scratch_vector_storage {F}(s:state 64 F)parent l data count cap hp (P:word 64->Prop):
heap_ptr_at s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->
vector_words s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->
w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->frame_log_storage s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem append_spare_scratch_vector {F}(s t:state 64 F) parent l data count cap hp entry rv:
mapped s ->frame_record parent ->heap_ptr_at s hp ->w2n hp<=scratchStart ->gas_cell s parent 88=panSem.Word l ->
vector_words s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->
has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
gas_cell t data(count*8)=panSem.Word entry /\scratch_log_vector_from t parent (w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:frame_log_storage s parent l hp (fun _=>False)).
{ exact(scratch_vector_storage s parent l data count cap hp _ H Lim (fun _ Abs=>False_rect _ Abs) Vec ltac:(lia) ltac:(lia) Low Span End). }
destruct(append_frame_log s t parent entry l hp rv _ M Roof E L Field Store Run)as(top & _ & Field' & _).
change scratchEnd with 2965299200 in Roof.
destruct(appended_log_header s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n heap_limit)with scratchStart;lia)
ltac:(lia) ltac:(lia) Span ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)
E L Field Vec Run)as(Next & Size & Bounds & Cell & _).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End Qz1b40.

Module Qz1b41.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc7e Qzcdb Qz1c7 Qz194 Qz1072 Qz31f Qz100e Qz195 Qz7 Qz7f Qz5 Qz100d Qz7e Qz1 Qz103e.
Open Scope N_scope.
Import extra.
Import Qz1073 Qz4b Qz19d Qz3 Qz63 Qz101c.

Import Qz195.
Lemma own_output_allocation_memory {F}(s caller:state 64 F)key actual tail site args:
code s=guest_table ->lreach(allocated_call key 32(Seq(build_indexed actual)tail))s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->
memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _ (Absent Bad)).
Qed.
Theorem transaction_output_allocation_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply own_output_allocation_memory;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem receipt_output_allocation_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach receipt_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply own_output_allocation_memory;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End Qz1b41.

Module Qz1b42.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1073 Qz1075 Qz107d Qz108c Qz10c2 Qz1c7 Qz103e Qz103d Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz1 Qz101c Qz100e Qz1d Qz869 Qz17 Qz437 Qz1a2 Qz22 Qz436.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b41 Qz195 Qz1074.
Theorem first_two_output_frame input ctxt s0 k s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
(Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1) ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\start_key_before start a /\w2n a+8<=w2n hp) ->
(Some args=List.nth_error execute_builder_args 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"] in
lreach tx_root_allocation s(build_indexed actual)u ->
Qz7e.entry_call u(strlit "build_mpt_indexed")actual(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock u))) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here [First|Second] H Cap Cells Inputs Held.
- rewrite(transaction_output_allocation_memory s caller site args (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Trail Here First);exact Held.
- pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(execution_index_output_stage s caller "txroot" [loc "txs";loc "ntx";loc "txroot"] site args receipt_root_allocation hp frame C Trail Here
ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq) H Cap Held)as(z & Step & Rest & Fz & _).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite <-Shape in Visit;pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Visit))as Call.
apply(execution_discard_builder_frame input ctxt s0 k u z (loc "txs")(loc "ntx")(strlit "txroot") hp (heap_next hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(heap_next hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(receipt_output_allocation_memory z caller site args (lreach_code _ _ _ _ C Step) Rest Here Second);exact Fz.
Qed.
End Qz1b42.

Module Qz1b43.
Import Qz100d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10c9 Qz65a Qz659 Qz191 Qz7e Qz5 Qz19d Qz50 Qz39b Qz31f Qz10c6 Qzc7e Qzcdb Qz1073.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz10ca Qz1c7.
Definition post_loop_writer (f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit
["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End Qz1b43.

Module Qz1b44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz102d Qz320 Qz19d Qz31f Qz1d Qz100d Qz7e Qz2f4 Qz5 Qz3 Qz101c.
Open Scope N_scope.
Import Qz100e Qz1031 Qzb90 Qzb8f Qz162 Qz9ed Qzb52 Qz4b Qz1.
Import Qz103e Qz1073 Qz1c7.
Local Transparent guest_table.
Local Opaque guestAst.
Import Qz10f9 Qz10c2 Qz10be Qz10c1 Qz1a2 Qz869 Qz103d Qz1050 Qz29f Qz22 Qz19d.
Import SourceSemantics.
Import panProps.
Import Qzc7e.
Definition transaction_builder_args : list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition selects_transaction (args:list(exp 64)) := args=transaction_builder_args.
Local Lemma transaction_builder_owner {F}(start caller:state 64 F)site:
code start=guest_table ->reached Qz1d.entry_call start site caller ->
calls_here site(strlit "build_mpt_indexed")transaction_builder_args ->
exists block,reached Qz1d.entry_call start block_body block /\lreach block_body block site caller.
Proof.
intros C Path Here.
destruct(activation_split _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1d.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") transaction_builder_args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 ProofBatch0059.Qz103e.lists_checked) in M.
destruct ProofBatch0059.Qz103e.declarations as(B & S);destruct ProofBatch0059.Qz103e.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=block_body)by(unfold block_body;congruence);subst pc;eauto.
Qed.

Theorem transaction_inputs_from_selected_values input ctxt s0 k site caller ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->selected_array_values selects_transaction start ->
reached Qz1d.entry_call start site caller ->calls_here site(strlit "build_mpt_indexed")transaction_builder_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")transaction_builder_args(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(transaction_builder_owner start caller site C0 At Here)as(block & En & Path).
destruct(initialized_execution_arrays input ctxt s0 k block site caller transaction_builder_args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & Order & _ & Bound & Left & Right & Fit & Hp).
pose proof(path_code _ start C0 _ _ At)as C.
destruct(execution_descriptor_frontier rows caller site transaction_builder_args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller (strlit "txs")(strlit "txroot")tx n mark En Path (or_introl(conj eq_refl eq_refl))
eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(ProofBatch0060.Qz10c2.mapped_three_args (eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot")) _ _ _ Tx N Args)as(out & A).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold indexed_descriptor_call;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End Qz1b44.

Module Qz1b45.
Import Qz1a3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1073 Qz1075 Qz107d Qz108c Qz10c2 Qz1c7 Qz103e Qz103d Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz1 Qz101c Qz100e Qz1d Qz869 Qz17 Qz437 Qz1a2 Qz22 Qz436.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b41 Qz195 Qz1074.
Import Qz1b42 Qz1b43 Qz1b44 Qz10f9 Qz10c7 Qz10c0 Qz5da Qz5db Qz5f9 Qz634 Qz10c6 Qz65a Qz191 Qz10ca Qzc7e Qz40a.
Import Qz29d Qzfdc Qz10e3 Qz10bc Qz1072 Qzc82 Qz106f Qz10d6 Qz10be.
Local Lemma descriptor_lower_bound input ctxt s0 k block caller site args tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
has_word caller(strlit "txs")tx ->w2n sponge_frontier<=w2n tx /\start_key_before start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(prefix_before_calls_sound _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
destruct(reached_array_publication_locals start u M Base Sites (reached_trans _ _ _ _ _ _ Block At))
as(bo & arr & w & hp & (init & Seen & Heap) & A & _ & _ & _ & _ & Gap & _).
pose proof(lreach_lkeep (strlit "txs") receipt_alloc u site caller eq_refl To)as Same.
unfold has_word in Tx,A;rewrite Same,A in Tx;injection Tx as <-.
destruct(output_record_permanent_floor start init output_init M Base eq_refl Seen)as(ptr & H & Low & _).
unfold heap_ptr_at in Heap;rewrite Heap in H;injection H as <-.
pose proof(initialized_output_key_floor input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition output_prefix_frame tx rc mark n := separating_conjunction
(descriptor_prefix_assertion tx mark n)(descriptor_prefix_assertion rc mark n).
End Qz1b45.

Module Qz1b46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz10ea Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Definition receipt_suffix_writers(f:mlstring):=existsb(fun k=>bool_decide(f=k))
(map strlit ["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).


Definition log_store(p:prog 64):=match p with
|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl")
|Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp")
|_=>false end.
Import Qz4b2.


Local Definition log_control p:=log_store p ||memory_only_control p.
Local Definition log_calls f:=receipt_suffix_writers f ||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control log_control log_calls receipt_encoding_suffix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1b46.

Module Qz1b47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz10ea Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qzfe8 Qz34f Qz320 Qz63a Qz5d9 Qz5f9 Qz70 Qz159.
Definition array_tail_origins mark parent :=
origins_checked mark parent no_origin /\
excludes_site (disallowed_parent mark parent) (fun _=>true) receipt_tail=true /\
mark receipt_tail=false.
Example array_tail_stable_origins :
array_tail_origins stable_write_mark stable_write_seq /\ array_tail_origins stable_write_seq stable_alloc_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma array_tail_parent {F} mark parent (s u:state 64 F) q :
array_tail_origins mark parent -> code s=guest_table ->
reached receipt_tail s q u -> mark q=true ->
exists p v,reached receipt_tail s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_tail s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import Qzfe6.
Lemma array_tail_stable_list {F} (s u:state 64 F) (low:N) :
mapped s -> pointer_property(above_floor(low))s ->
reached receipt_tail s stable_length_write u ->
exists hp data,has_word u(strlit "stable_logs")hp /\ low<=w2n hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\ gas_cell u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First & Second).
destruct(array_tail_parent _ _ _ _ _ First (proj1 M) At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [stable_write_seq] in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(array_tail_parent _ _ _ _ _ Second (proj1 M) Seen ltac:(cbn [stable_write_seq];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [stable_alloc_site] in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ Prev)as C.
inversion Link;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as Bad;discriminate Bad end.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as BodyEq; subst;
assert(Inside:reached receipt_tail s (function_body guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H]) end.
destruct(observed_output_floor incorporation_factory receipt_tail s _ (function_body guestFn_lst_new) low factory_excludes_heap_primitives (proj1 M) ltac:(pose proof receipt_array_cuts;tauto) Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(heap_list_vector_header (set_locals ls(dec_clock x)) u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(heap_next hp(n2w 24));split;[apply bind_same|auto].
Qed.


Theorem stable_log_length_frame {F}(rows s:state 64 F) top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
normal_frame receipt_encoding_suffix s (fun st=>holds frame(memory st)) stable_length_write.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(array_tail_stable_list rows u (w2n top) M ltac:(exists top;split;[exact H|lia]) Site)
as(hp & data & Ptr & Bound & Room & _).
pose proof(increment_eval _ _ _ (n2w 8) Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold stable_length_write in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- apply(store_above u t _ (Var Local(strlit "nl")) _ (w2n top)(path_mapped _ _ _ _ M Site) Addr).
+ rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
+ exact E.
+ lia.
Qed.
End Qz1b47.

Module Qz1b48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz10ea Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qzfe8 Qz34f Qz320 Qz63a Qz5d9 Qz5f9 Qz70 Qz159.
Import Qz1b47 Qz1092 Qz46b Qz99b Qz172 Qz60 Qz4bf Qz3c Qz31c.
Local Example stable_read_origin:array_tail_origins stable_read_mark stable_length_before_read.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem array_tail_buffer_read {F}(s u:state 64 F)(low:N) q v:
mapped s -> pointer_property(above_floor(low))s ->
reached receipt_tail s (Dec(strlit "stable_lp")One stable_ptr_read q)u ->
eval u stable_ptr_read=Some v ->
exists data,v=ValWord data /\low<=w2n data<=w2n heap_limit.
Proof.
intros M Floor At V.
destruct(array_tail_parent _ _ _ _ _ stable_read_origin (proj1 M) At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn [stable_length_before_read] in Q;apply andb_true_iff in Q as(A & B).
apply stable_store_syntax in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached receipt_tail s stable_length_write x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(array_tail_stable_list s x low M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:has_word u(strlit "stable_logs")hp).
{ unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H. }
pose proof(increment_eval _ _ _ (n2w 8) H)as Addr.
assert(Cell:gas_cell u hp 0=panSem.Word data).
{ unfold gas_cell in *;rewrite(store_above x u _ (Var Local(strlit "nl")) _ (w2n hp+8)
(path_mapped _ _ _ _ M Site) Addr ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia) Write).
- exact Ptr.
- rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(list_field_value u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem array_tail_copy_destination {F}(s u:state 64 F) (low:N):
mapped s ->pointer_property(above_floor(low))s ->
reached receipt_tail s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & _ & Bad & _ & Ex).
assert(Root:before_cut stable_read_mark stable_element_mark (fun _=>true) receipt_tail=true)by reflexivity.
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;change(In(read_signature p)[stable_signature])in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(array_tail_buffer_read s x low _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.

Import Qz1b46.
Definition vector_slot_store p:=match p with Store(Var Local _) _=>log_store p|_=>false end.
Definition stable_log_store p:=log_store p &&negb(vector_slot_store p).
Local Example two_stable_stores:guest_sites stable_log_store receipt_tail=[stable_length_write;stable_element_store].
Proof. vm_compute;reflexivity. Qed.
Theorem stable_log_store_frame {F}(rows s:state 64 F)top frame p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->stable_log_store p=true ->
normal_frame receipt_encoding_suffix s (fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(stable_log_length_frame rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(array_tail_copy_destination rows u (w2n top) M ltac:(exists top;split;[exact H|lia]) Site)as(dst & Addr & Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+ unfold stable_element_store in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(log_index_address(strlit "lp"))));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
+ exact(store_above u t _ _ dst (w2n top)(path_mapped _ _ _ _ M Site) Addr Old E a ltac:(lia)).
Qed.
End Qz1b48.

Module Qz1b49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz10ea Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz1b46 Qzbe7 Qz191 Qz10e9 Qzbe8 Qz65a Qzb8f.
Import Qz1b48 Qz2b7 Qz50.




Definition transaction_to_receipt_frames {F}(en:state 64 F)tx rc mark i:=
forall v u,reached tx_body en descriptor_tail v ->caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail v ->
indexed_descriptor_values v tx mark(i+1) ->indexed_descriptor_values v rc mark i ->
indexed_descriptor_values u tx mark(i+1) /\indexed_descriptor_values u rc mark i.
End Qz1b49.

Module Qz1b4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qzbe7 Qzbe8 Qz10e9 Qz10ea Qz191 Qz50.
Import Qze6d Qz73d Qz63c Qzfe4.
Inductive descriptor_factory:= log_list | fresh_table | transaction_environment | fresh_message.
Definition descriptor_factory_name k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new"
|transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition descriptor_factory_body k:=function_body(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new
|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition descriptor_factories f:=existsb(fun k=>bool_decide(f=descriptor_factory_name k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition factory_start(p:prog 64):=match p with DecCall k One f [Const _] _=>bool_decide(f=strlit "alloc") &&
existsb(fun x=>bool_decide(k=x))(map strlit ["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(excluded_entry factory_start Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,factory_start(descriptor_factory_body k)=true /\
exists ps,FLOOKUP guest_table(descriptor_factory_name k)=Some(ps,(descriptor_factory_body k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem descriptor_factory_frames {F}(rows s:state 64 F)root top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows root s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
returning_frame_calls root s(fun st=>holds frame(memory st))descriptor_factories.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k & _ & Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark & ps & Fn).
assert(Eq:p=descriptor_factory_body k)by(eapply(mapped_body rows _ _ _ _ _ _ _ _ (proj1 M) Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(reached_trans _ _ _ _ _ _ Path At)as To.
destruct(observed_output_floor factory_start receipt_tail rows u (descriptor_factory_body k) (w2n top) factory_floor_check (proj1 M)
ltac:(pose proof receipt_array_cuts;tauto) ltac:(exists top;split;[exact H|lia]) To Mark)as(hp & Heap & Old & Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[descriptor_factory_body]in Run.
- exact(fresh_list_keeps_cell u z hp _ a Mu Heap Limit ltac:(lia) Run).
- exact(fresh_table_keeps_cell u z hp _ a Mu Heap Limit ltac:(lia) Run).
- destruct(new_environment_heap_prefix u z v (proj1 Mu) Run)as(ptr & P & _ & Keep).
unfold heap_ptr_at in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(new_message_heap_prefix u z v (proj1 Mu) Run)as(ptr & P & _ & Keep).
unfold heap_ptr_at in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End Qz1b4a.

Module Qz1b4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz10e3 Qz106f Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qzbe7 Qzbe8 Qz10e9 Qz10ea Qz191 Qz50.


Definition counter_write(p:prog 64):=match p with
|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80)
|_=>false end.


Definition transaction_mutator f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if transaction_mutator f then true else returning_memory_reader 8 f.


Lemma counter_write_location p:counter_write p=true ->exists off op xs,
p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold counter_write;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma middle_counter_frame {F}(en:state 64 F)bo frame p:
code en=guest_table ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
(forall a,cells frame a ->w2n bo+88<=w2n a) ->
counter_write p=true ->normal_frame tx_body en (fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(counter_write_location p Mark)as(off & op & xs & -> & Bound).
intros s t r At E Good Held.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) At))as K.
assert(A:eval s (Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite <-(n2w_w2n off);apply gas_address_eval;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n off),frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qz1b4b.

Module Qz1b4c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.
Import Qz1096 Qz1093 Qz1092 Qz46b Qz1094 Qz320 Qz34f Qz1b46 Qz1b49 Qz95b Qz45b Qz1b48 Qzfe8 Qz1091 Qz10a7.
Definition suffix_origins mark parent:=
origins_checked mark parent no_origin /\
excludes_site(disallowed_parent mark parent)(fun _=>true)receipt_encoding_suffix=true /\mark receipt_encoding_suffix=false.
Lemma suffix_parent {F} mark parent(s u:state 64 F)q:suffix_origins mark parent ->code s=guest_table ->
reached receipt_encoding_suffix s q u ->mark q=true ->
exists p v,reached receipt_encoding_suffix s p v /\child_run p v q u /\parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_encoding_suffix s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,
suffix_origins(pushed_store_mark stable)(pushed_store_parent stable) /\
suffix_origins(pushed_store_parent stable)push_parent_mark /\
map bound_call_signature(guest_sites(immediate_mark(pushed_store_parent stable))receipt_encoding_suffix)=
[receipt_push_signature stable;receipt_push_signature stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition suffix_vector_slots {F}(s:state 64 F) frame:=forall stable tail u l,
reached receipt_encoding_suffix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->returning_log_slot u l (cells frame).

Theorem suffix_destination_separate {F}stable (s u:state 64 F) frame dst:
code s=guest_table ->suffix_vector_slots s frame ->reached receipt_encoding_suffix s (pushed_store stable)u ->
eval u (Var Local(list_slot_name stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First & Second & Shapes).
assert(Mark:pushed_store_mark stable(pushed_store stable)=true)by(destruct stable;reflexivity).
destruct(suffix_parent _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [pushed_store_parent]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:pushed_store_parent stable(Seq(pushed_store stable) q2)=true)by(cbn [pushed_store_parent];rewrite Mark,R;reflexivity).
destruct(suffix_parent _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [push_parent_mark]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup) as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(reached_selected (immediate_mark(pushed_store_parent stable)) _ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map bound_call_signature _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:bound_call_signature cmd=receipt_push_signature stable)by(destruct Sig as[<-|[<-|[]]];reflexivity) end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct(receipt_push_entry stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(function_body guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn [eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import Qzfe2 Qzb19 Qz196 Qz1012 Qz248.
Example suffix_payload_sites:
suffix_origins(payload_mark receipt_log_pointer)(payload_parent receipt_log_pointer) /\
forallb(excluded_entry(payload_parent receipt_log_pointer) outside_transaction_entry)(functions guestAst)=true /\
checked_spine(payload_parent receipt_log_pointer)outside_transaction_entry receipt_encoding_suffix=true /\
shape_spine(payload_parent receipt_log_pointer)(payload_name receipt_log_pointer)(payload_accept receipt_log_pointer)false receipt_encoding_suffix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem typed_suffix_store {F}(s u:state 64 F) a e v:
code s=guest_table ->reached receipt_encoding_suffix s (Store a e) u ->payload_mark receipt_log_pointer (Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin & Closed & Check & Shape).
destruct(suffix_parent _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ (accepted_payload_shape receipt_log_pointer) Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn [payload_mark]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
cbn[payload_name]in Var;destruct(shaped_one raw Sh)as(w & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End Qz1b4c.

Module Qz1b4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1096 Qz1093 Qz1092 Qz46b Qz1094 Qz320 Qz34f Qz1b46 Qz1b49 Qz95b Qz45b Qz1b48 Qzfe8 Qz1091 Qz10a7 Qz2b7 Qz29f.
Definition other_receipt_writers f:=receipt_suffix_writers f && negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map bound_call_signature(collect_sites push_command receipt_encoding_suffix)=
[receipt_push_signature false;receipt_push_signature true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites vector_slot_store receipt_encoding_suffix=[pushed_store false;pushed_store true].
Proof. reflexivity. Qed.
Local Lemma vector_store_frame {F}(s:state 64 F)frame stable:
code s=guest_table ->suffix_vector_slots s frame ->
normal_frame receipt_encoding_suffix s(fun st=>holds frame(memory st))(pushed_store stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold pushed_store in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(list_slot_name stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _ <-;reflexivity].
destruct(eval u(push_store_payload stable))as[val|]eqn:V;[|injection E as _ <-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(typed_suffix_store s u _ _ val C At eq_refl V)|exact(scalar_load_word _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _ <-;[|reflexivity].
refine(misses_words_sound _ _ _ _ _ _ _ W);split;[exact(suffix_destination_separate stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma suffix_push_calls {F}(s:state 64 F)frame:code s=guest_table ->suffix_vector_slots s frame ->
lexical_frame_calls receipt_encoding_suffix s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:push_command site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map bound_call_signature _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply push_signature_site;symmetry;exact E. }
destruct Bind as(stable & tail & ->);destruct Here as(_ & <-).
destruct(receipt_push_entry stable u pc ls rt(lreach_code _ _ _ _ C At) Enter)as(l & Operand & -> & State).
rewrite State in Run;destruct(Slots stable tail u l(lreach_reached _ _ _ _ At) Operand z rv Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem receipt_suffix_frame {F}(rows s t:state 64 F)top ret frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->suffix_vector_slots s frame ->
lexical_frame_calls receipt_encoding_suffix s(fun st=>holds frame(memory st))other_receipt_writers ->
holds frame(memory s) ->evaluate(receipt_encoding_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(path_code _ _ (proj1 M) _ _ Path)as C.
refine(checked_lexical_frame_control receipt_encoding_suffix s (fun st=>holds frame(memory st)) C Qz1b46.log_control Qz1b46.log_calls _ _
receipt_encoding_suffix Qz1b46.receipt_suffix_checked s t _ (lr0 _ _) Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold Qz1b46.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+ apply Bool.orb_true_iff in Both as[W|New].
* destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(suffix_push_calls s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold other_receipt_writers;rewrite W,Push;reflexivity|exact Enter].
* apply bool_decide_spec in New;subst f.
exact(call_at_lexical_site _ _ _ _ _ _ _ _ _ _ _ C (descriptor_factory_frames rows s _ top frame M H Cap Path Cells) At Here eq_refl Enter).
+ exact(call_at_lexical_site _ _ _ _ _ _ _ _ _ _ _ C(returning_memory_reader_sound _ _ frame 8 C) At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply frame_at_lexical_site;exact(memory_only_control_sound _ _ frame p Prim)].
destruct(vector_slot_store p)eqn:Push.
+ intros u z r At;pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply vector_store_frame;[exact C|exact Slots|exact(lreach_reached _ _ _ _ At)|exact C|exact Slots|exact(lreach_reached _ _ _ _ At)].
+ apply frame_at_lexical_site;apply(stable_log_store_frame rows s top frame p M H Cap Path Cells);unfold stable_log_store;rewrite Log,Push;reflexivity.
Qed.
End Qz1b4d.

Module Qz1b4e.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.
Definition vector_above {F}(s:state 64 F)(top l:word 64):=exists data count cap,
vector_words s l data count cap /\count<=cap /\w2n top<=w2n l /\w2n l+24<=w2n heap_limit /\
w2n top<=w2n data /\w2n data+8*cap<=w2n heap_limit.
Definition suffix_vector_layouts {F}(s:state 64 F)top:=forall stable tail u l,
reached receipt_encoding_suffix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->vector_above u top l.
Theorem suffix_vector_slots_above {F}(rows s:state 64 F)top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->suffix_vector_layouts s top ->suffix_vector_slots s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data & n & cap & (Base & Count & Capacity) & Size & Header & HeaderEnd & Data & End).
pose proof(reached_trans _ _ _ _ _ _ Path Site)as To.
destruct(observed_output_floor push_parent_mark receipt_tail rows u _ (w2n top) push_excludes_heap_writers (proj1 M)
ltac:(pose proof receipt_array_cuts;tauto) ltac:(exists top;split;[exact H|lia]) To eq_refl)as(hp & Heap & Old & Limit).
change(w2n heap_limit)with 2952790016 in *.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(log_slot_from_layout u l data hp n cap _ (path_mapped _ _ _ _ M To) Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own [->| ->];specialize(Cells _ Own).
+ rewrite frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own [(off & In & ->)|(High & _)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition receipt_suffix_effects {F}(en:state 64 F)tx rc mark top i:=forall s,reached tx_body en receipt_encoding_suffix s ->
suffix_vector_layouts s top /\lexical_frame_calls receipt_encoding_suffix s
(fun st=>holds(output_prefix_frame tx rc mark(i+1))(memory st))other_receipt_writers.
Theorem receipt_preservation_from_layout {F}(rows en:state 64 F)tx rc mark top n i:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n mark<=w2n heap_limit ->reached receipt_tail rows tx_body en ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->
transaction_to_receipt_frames en tx rc mark i ->receipt_suffix_effects en tx rc mark top i ->
process_output_preservation en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout & Writers).
set(frame:=output_prefix_frame tx rc mark(i+1)).
assert(T:=fun a C=>prefix_cell_range tx mark (i+1) a C ltac:(lia)).
assert(R:=fun a C=>prefix_cell_range rc mark (i+1) a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a [A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(receipt_suffix_frame rows s t top ret frame M H ltac:(lia) To Cells (suffix_vector_slots_above rows s top frame M H ltac:(lia) To Cells Layout) Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End Qz1b4e.

Module Qz1b4f.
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
Import Qz437 Qzdb Qz1 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz2c8 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd27.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7.
Import Qzd24 Qzcd3 Qzd25 Qzd26 Qzd28 Qz10d9 Qz10df Qzcd1 Qz196 Qz10c0 Qz10dc Qz10de Qzc7e Qzc82 Qz46 Qz39b Qz40a Qzc7d Qz1a2 Qz19d Qz191 Qz7f Qz4be Qz4bf Qz511 Qz248 Qz63 Qz162.
Import Qz159.
Local Definition way {F}(last:state 64 F):=(caller_path beacon_site_mark first_system_site last).
Lemma beacon_factory_binding {F} k key args q(s last:state 64 F) bo limit fields:
mapped s ->output_fields s bo limit fields ->
way last(DecCall key One(block_factory_name k)args q)s ->
exists pc ls rt v z,Qz7e.entry_call s(block_factory_name k)args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\
let bound:=set_var key(ValWord v)(set_locals(locals s)z) in
mapped bound /\output_fields bound bo limit fields /\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One |- _=>destruct(shaped_one v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:Qz7e.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
split;[exact(mapped_preserved _ en fin _ E M)|split;[exact(output_factory_fields k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma beacon_publish_field {F} q(s last:state 64 F) bo limit fields name off value:
mapped s ->output_fields s bo limit fields ->has_word s name value ->off+8<=88 ->
(forall j v,List.In(j,v)fields ->j<>off) ->beacon_site_mark(output_pair_site name off q)=false ->
way last(output_pair_site name off q)s ->
exists next,mapped next /\output_fields next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold output_pair_site in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>
destruct(output_fields_store_scalar s mid bo limit fields off (Var Local name) value Live NameWord ltac:(lia) Apart E)as((B & L & Floor & Kept) & Slot);
exists mid;split;[exact(mapped_preserved _ s mid None E M)|split;[|assumption]] end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x [Eq|Old];[injection Eq as <- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma descriptor_allocation_floor {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:
mapped s ->output_fields s bo limit fields ->
extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->Qz7e.entry_call s(strlit "alloc")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->
let bound:=set_var key(ValWord value)(set_locals(locals s)z) in
output_fields bound bo limit fields ->limit<=w2n value /\output_fields bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A (vs & V & L & _) E bound Kept;rewrite A in V;injection V as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(heap_alloc_return en z bytes (ValWord value)(proj1 M) eq_refl E)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
destruct Live as(_ & Base & (h & Old & Low & Cap) & _);change(heap_ptr_at s value)in H;unfold heap_ptr_at in H;rewrite H in Old;injection Old as <-.
specialize(Grow Cap);destruct Kept as(B & _ & _ & Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma list_before_beacon {F} key args q(s last:state 64 F)bo limit fields off:
mapped s ->output_fields s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
beacon_site_mark(output_pair_site key off q)=false ->
way last(DecCall key One(strlit "lst_new")args(output_pair_site key off q))s ->
exists next,mapped next /\output_fields next bo limit fields /\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(beacon_factory_binding BlockList key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & _ & _ & Mb & Live & Path).
destruct(beacon_publish_field q _ last bo limit fields key off val Mb Live (bind_same _ _ _) Small Apart Unmarked Path)as(v & Mv & (B & Bound & Floor & Entries) & Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma allocation_before_beacon {F} key args q(s last:state 64 F)bo limit fields off bytes:
mapped s ->output_fields s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->
off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->beacon_site_mark(output_pair_site key off q)=false ->
way last(DecCall key One(strlit "alloc")args(output_pair_site key off q))s ->
exists next value,limit<=w2n value /\mapped next /\output_fields next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(beacon_factory_binding BlockAllocate key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & Ent & Run & Mb & Live & Path).
destruct(descriptor_allocation_floor s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low & New).
destruct(beacon_publish_field q _ last bo _ fields key off val Mb New (bind_same _ _ _) Small Apart Unmarked Path)as(v & Mv & Lv & Tail).
exists v,val;auto.
Qed.
Local Lemma fields_at_beacon {F}(s t:state 64 F)bo limit fields:
mapped s ->output_fields s bo limit fields ->way t bal_initialization_site s ->output_fields t bo limit fields.
Proof.
intros M L Path.
change(way t (Seq setup_builder_call (Seq Skip first_system_site))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(setup_builder_call,s)=(None,?mid),R:caller_path _ _ _ (Seq Skip _) _ |- _=>
rename E into Call;assert(Lm:output_fields mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end;match goal with Q:caller_path _ _ _ first_system_site _ |- _=>rewrite <-(stopped_caller_state _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & mid' & _ & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct L as(B & Gap & Floor & Entries);set(fr:=prior_words limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(builder_framed_prior F en mid' bo limit fr rv (fun _ x=>x) M
(conj B(conj Floor (fun a _=>eq_refl))) Run)as(Bf & H & Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small & Dom & Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell in *;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h & _ & Fits & _);rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem beacon_descriptor_allocations {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start first_system_site b ->
exists pub bo tx rc req n,reached Qz1d.entry_call start receipt_alloc pub /\
has_word pub(strlit "ntx")n /\has_word b(strlit "ntx")n /\
w2n bo+88<=w2n tx /\w2n tx+w2n(array_bytes n)<=w2n rc /\w2n rc+w2n(array_bytes n)<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(pub & Pub & Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(lexical_prefix _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(checked_pair_order _ M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(timed_transaction_array_publication start pub 0 M B Prior Saved Pub (N.le_0_l _))
as(bo & tx & n & hp & Ntx & Bo & Dom & Slot & Gap & Size & H & Cap & _).
assert(Fields:output_fields pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x [Eq|[]];injection Eq as <- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[count_bytes]=Some[ValWord(array_bytes n)]).
{ cbn[count_bytes extra.OPT_MMAP eval Qz195.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(array_bytes n)]);unfold array_bytes;rewrite (proj1 WORD_ADD_0);reflexivity. }
destruct(allocation_before_beacon (strlit "rcs")[count_bytes] after_receipt_array pub b bo (w2n hp) _ 32 (array_bytes n)
Mp Fields Args ltac:(lia) ltac:(different_offsets) eq_refl Trail)as(v & rc & RcLow & Mv & Fv & Pv).
destruct(list_before_beacon (strlit "logs") _ before_request_array v b bo _ _ 40 Mv Fv ltac:(lia) ltac:(different_offsets) eq_refl Pv)as(w & Mw & Fw & Pw).
destruct(allocation_before_beacon (strlit "reqs")req_args after_request_publish w b bo _ _ 56 (n2w 128)
Mw Fw eq_refl ltac:(lia) ltac:(different_offsets) eq_refl Pw)as(z & req & ReqLow & Mz & Fz & Pz).
set(next:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(list_before_beacon (strlit "rls") _ next z b bo _ _ 72 Mz Fz ltac:(lia) ltac:(different_offsets) eq_refl Pz)as(y & My & Fy & Py).
assert(Final:output_fields b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>
apply(fields_at_beacon mid b bo _ _ (mapped_preserved _ y mid None W My));
[apply(output_fields_store_above y mid bo _ _ 80 _ My Fy ltac:(lia) ltac:(different_offsets) W)|assumption]end. }
assert(Name:has_word b(strlit "ntx")n).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End Qz1b4f.

Module Qz1b50.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3ad Qzbe7.
Import Qzc7c Qzc7b Qz865 Qz869.
Import Qzc7e Qz10e0 Qz191 Qz19a6 Qz4be Qz511 Qz248.
Import Qz4da Qzc7f.
Definition publication_loop_path:=spine_route block_tx_spine receipt_tail.
Example publication_loop_checked:unique_route publication_loop_path block_tx_spine receipt_tail (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:
forallb(cut_entry alloc_output_mark ProofBatch0060.Qz10e0.pending_publication before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark ProofBatch0060.Qz10e0.pending_publication before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark ProofBatch0060.Qz10e0.pending_publication before_block_output receipt_tail=false /\
forallb(excluded_entry ProofBatch0060.Qz10e0.pending_publication Qz5da.writer_family)(functions guestAst)=true /\
excludes_site ProofBatch0060.Qz10e0.pending_publication Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry ProofBatch0060.Qz10e0.pending_publication clear_family)(functions guestAst)=true /\excludes_site ProofBatch0060.Qz10e0.pending_publication clear_family clear_output=true /\
ProofBatch0060.Qz10e0.pending_publication output_init=false /\ProofBatch0060.Qz10e0.pending_publication(Seq clear_output output_tail)=false /\ProofBatch0060.Qz10e0.pending_publication receipt_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz162 Qz4b Qz516.
Theorem loop_publication_frontier {F}(start initial:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists rows bo top,reached Qz1d.entry_call start receipt_tail rows /\reached receipt_tail rows(Seq tx_loop tx_loop_tail)initial /\
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at rows top /\w2n bo+88<=w2n top<=w2n heap_limit.
Proof.
intros M B Sites I.
destruct(recover_route _ _ _ _ start initial publication_loop_checked (proj1 M) I)as(rows & R & Path).
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
destruct(block_record_at_observer ProofBatch0060.Qz10e0.pending_publication receipt_tail start rows 0 publication_after_block_record M B Pr Sv R (N.le_0_l _))
as(bo & top & Name & Hp & Range).
exists rows,bo,top;split;[exact R|split;[exact(route_reaches _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End Qz1b50.

Module Qz1b51.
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
Import Qz437 Qzdb Qz1 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz2c8 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd27.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7.
Import Qzd24 Qzcd3 Qzd25 Qzd26 Qzd28 Qz10d9 Qz10df Qzcd1 Qz196 Qz10c0 Qz10dc Qz10de Qzc7e Qzc82 Qz46 Qz39b Qz40a Qzc7d Qz1a2 Qz19d Qz191 Qz7f Qz4be Qz4bf Qz511 Qz248 Qz63 Qz162.
Import Qz159.
Import Qz1b4f Qz1b50 Qz10e0 Qz10bf Qzfe6 Qz112d Qz10dd Qz1877.
Import Qz4d Qz183.
Local Abbreviation way:=Qz1b4f.way.
Local Example published_rows_unique:
forallb(excluded_entry ProofBatch0060.Qz10e0.pending_publication outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated ProofBatch0060.Qz10e0.pending_publication outside_beacon p)) Qz1d.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route beacon_site_mark receipt_tail in
unique_route route beacon_site_mark receipt_tail first_system_site /\spine_check route beacon_site_mark beacon_site_mark receipt_tail=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma vector_before_beacon {F} key q(s b:state 64 F)bo limit fields off:
mapped s ->output_fields s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
beacon_site_mark(output_pair_site key off q)=false ->
way b(DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q))s ->
exists next l,limit<=w2n l /\w2n l+24<=w2n(heap_next l(n2w 24)) /\mapped next /\output_fields next bo (w2n(heap_next l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(beacon_factory_binding BlockList key block_list_args _ s b bo limit fields M Live Path)as(pc & ls & rt & l & z & Ent & Run & Mb & Kept & After).
destruct(block_list_entry s pc ls rt (proj1 M) Ent)as(-> & Eq);rewrite Eq in Run.
destruct Live as(_ & _ & (h & Ptr & Low & Cap) & _).
destruct(heap_list_vector_storage (initial_vector_entry s) z h _ (proj1 M) Ptr Cap Run)as(esz & n & Width & Count & Stop & Bound & Same & Header & _);injection Same as <-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as <-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as <-.
destruct Kept as(Name & Gap & Old & Slots).
assert(Later:output_fields (set_var key(ValWord l)(set_locals(locals s)z)) bo (w2n(heap_next l(n2w 24))+128) fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(beacon_publish_field q _ b bo _ fields key off l Mb Later (bind_same _ _ _) Small Apart No After)as(next & Mn & Fn & Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem first_beacon_vector_allocation_order {F}(start rows b:state 64 F)bo top:
mapped start ->reached Qz1d.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1d.entry_call start first_system_site b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n logs+24<=w2n(heap_next logs(n2w 24)) /\w2n(heap_next logs(n2w 24))+128<=w2n rls /\allocated_through (w2n(heap_next rls(n2w 24))+128)(globals b) /\leaf_table_slot b bo 40 logs /\leaf_table_slot b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route (proj1 M) First)as(other & Other & Path).
destruct published_rows_unique as(Closed & Static).
assert(other=rows)by(exact(unique_marked_state _ _ Closed Qz1d.entry_call start receipt_tail other rows (proj1 M) Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(lexical_prefix _ _ _ _ _ rows b Route Scan (proj1 Mr) Path)as Way.
destruct(after_seq_path beacon_site_mark first_system_site b rows (Store(gas_addr(strlit "bo")32)(Var Local(strlit "rcs"))) after_receipt_array eq_refl Way)as(first & Wrote & Rest).
pose proof(proj2(store_keeps_bindings _ _ _ _ Wrote))as G.
assert(Fields:output_fields first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold heap_ptr_at;rewrite G;exact Hp|lia]|intros j x []]]]).
destruct(vector_before_beacon (strlit "logs") before_request_array first b bo _ [] 40 (mapped_preserved _ rows first None Wrote Mr) Fields ltac:(lia) ltac:(different_offsets) eq_refl Rest)as(w & logs & Low & LogHeader & Mw & Fw & Pw).
destruct(Qz1b4f.allocation_before_beacon (strlit "reqs")req_args after_request_publish w b bo _ _ 56 (n2w 128) Mw Fw eq_refl ltac:(lia) ltac:(different_offsets) eq_refl Pw)as(z & req & Req & Mz & Fz & Pz).
set(next:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(vector_before_beacon (strlit "rls") next z b bo _ _ 72 Mz Fz ltac:(lia) ltac:(different_offsets) eq_refl Pz)as(y & rls & High & StableHeader & My & Fy & Py).
assert(Final:output_fields b bo(w2n(heap_next rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(after_seq_path beacon_site_mark first_system_site b y (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site eq_refl Py)as(mid & W & PathEnd).
apply(Qz1b4f.fields_at_beacon mid b bo _ _ (mapped_preserved _ y mid None W My)).
- apply(output_fields_store_above y mid bo _ _ 80 _ My Fy ltac:(lia) ltac:(different_offsets) W).
- exact PathEnd. }
destruct Final as(Owner & _ & Credit & Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem first_beacon_vector_headers {F}(start rows b:state 64 F)bo top:
mapped start ->reached Qz1d.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1d.entry_call start first_system_site b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n top<=w2n rls /\leaf_table_slot b bo 40 logs /\leaf_table_slot b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(first_beacon_vector_allocation_order start rows b bo top M Rows Hp Name R First)
as(logs & rls & B & L & H & Order & Credit & LS & RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End Qz1b51.

Module Qz1b52.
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
Import Qz10db Qz4da Qz4be Qz4bf Qzc7e Qzc80 Qz10da Qz194.
Definition write_block_count:prog 64:=Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")).
Definition count_and_builder:=Seq write_block_count after_output_factories.
Definition count_and_builder_mark(p:prog 64):=match p with
|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx")
|_=>false end.
Definition count_publish_route:=spine_route count_and_builder_mark receipt_alloc.
Example block_count_binding:
unique_route count_publish_route count_and_builder_mark receipt_alloc count_and_builder /\
slot_route(strlit "ntx")count_publish_route receipt_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_publication_count {F}(start s:state 64 F):
mapped start ->reached Qz1d.entry_call start count_and_builder s ->
exists n,has_word s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route & Slot).
destruct(recover_route _ _ _ _ start s Route (proj1 M) R)as(pub & P & Path).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn [count_publish_route spine_route receipt_alloc]in Path;destruct Path as(q & a & [= <-] & Edge & _).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[count_bytes]receipt_tail)pub receipt_tail a)in Edge;
inversion Edge;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & A & _);destruct(count_bytes_read _ _ A)as(n & Ntx & _);exists n;unfold has_word;rewrite Loc;exact Ntx end.
Qed.
End Qz1b52.

Module Qz1b53.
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
Import Qz10db Qz10dc Qz1b52 Qz10da Qz4d1 Qz51 Qz8c Qz3c Qz172 Qz196.
Definition vector_setup_route receipt p:=forall F(start s en:state 64 F)bo low frame,
mapped start ->reached Qz1d.entry_call start p s ->reached p s message_wrapper en ->funded_block_frame s bo low frame ->
(forall x,cells frame x ->w2n x+8<=low) ->
(forall off,vector_offset receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->
exists t,reached Qz1d.entry_call start after_output_factories t /\reached after_output_factories t message_wrapper en /\funded_block_frame t bo low frame.
Lemma global_slot_preserves_frame {F}(s t:state 64 F)bo low frame off e value:
funded_block_frame s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->funded_block_frame t bo low frame.
Proof.
intros(Bo & Floor & Held) Away V Run;destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ _ Bo) V Run)as(_ & _ & Keep).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma on_setup_store {F}(s en:state 64 F) a e q:
code s=guest_table ->reached (Seq(Store a e)q)s message_wrapper en ->
exists t,evaluate(Store a e,s)=(None,t) /\child_run (Seq(Store a e)q)s q t /\reached q t message_wrapper en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Mark).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(excluded_reach _ _ Ex _ _ _ _ C (eq_refl:excludes_site message_alloc_head Qz5da.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma vector_count_route receipt:vector_setup_route receipt count_and_builder.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(reached_publication_count start s M Root)as(n & Ntx).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct(on_setup_store s en _ _ _ C Path)as(t & Write & Edge & Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(global_slot_preserves_frame s t bo low frame 80 (Var Local(strlit "ntx")) n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition publish_slot key off q:prog 64:=Seq(Store(gas_addr(strlit "bo")off)(Var Local key))q.
Lemma vector_factory_route receipt k key args off q:heap_list_family(block_factory_name k)=true ->vector_offset receipt<off<=80 ->
vector_setup_route receipt q ->vector_setup_route receipt(DecCall key One(block_factory_name k)args(publish_slot key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path (Bo & Floor & Held) Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & st & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Ex _ _ _ _ _ _ (proj1 Ms) H A)as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(shaped_one v H)as[w ->]end.
lazymatch goal with H:Qz7e.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>
destruct(block_factory_frame k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' & Post);
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 Ms) H ltac:(destruct k;reflexivity))as Ok;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked)(pr,st0)(proj1 Ms) Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in * end.
assert(Croot:reached Qz1d.entry_call start(publish_slot key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:funded_block_frame caller bo low frame)by(split;[unfold caller;cbn [set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(on_setup_store caller en _ _ _ (path_code _ _ (proj1 M) _ _ Croot) Tail)as(t & Write & Put & Rest).
apply(Next F start t en bo low frame M (reached_child _ _ _ _ _ _ Croot Put) Rest
(global_slot_preserves_frame caller t bo low frame off (Var Local key) w Ready (Away off O)(bind_same _ _ _)Write) Owned Away).
Qed.
Theorem published_vector_route:forall receipt,vector_setup_route receipt(vector_continuation receipt).
Proof.
intros [];first[apply vector_count_route|apply(vector_factory_route false BlockAllocate (strlit "reqs") _ 56);[reflexivity|cbn;lia|]];
first[apply vector_count_route|apply(vector_factory_route false BlockList (strlit "rls") _ 72);[reflexivity|cbn;lia|apply vector_count_route]].
Qed.
End Qz1b53.

Module Qz1b54.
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
Import Qz10db Qz10dc Qz1b52 Qz10da Qz4d1 Qz51 Qz8c Qz3c Qz172.
Import Qz1b53.
Definition vector_header_cells(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/ a=(l+n2w 8)%w \/a=(l+n2w 16)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same (D & N & C);repeat split;rewrite Same;auto.
Defined.
Definition published_vector_frame receipt(bo l data:word 64):=separating_conjunction
(word_points_to(bo+n2w(vector_offset receipt))%w(panSem.Word l))(vector_header_cells l data).
Lemma published_vector_footprint receipt(bo l data:word 64):
w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n heap_limit ->
(forall x,cells(published_vector_frame receipt bo l data)x ->w2n x+8<=w2n data+128) /\
(forall off,vector_offset receipt<off<=80 ->~cells(published_vector_frame receipt bo l data)(bo+n2w off)%w) /\
disjoint_cells(cells(word_points_to(bo+n2w(vector_offset receipt))%w(panSem.Word l)))(cells(vector_header_cells l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:vector_offset receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x [->|[->|[->| ->]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O [E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem initialized_vector_canonical {F} receipt(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock en ->
exists t bo l data hp,reached Qz1d.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\gas_cell t bo(vector_offset receipt)=panSem.Word l /\
vector_words t l data 0 16 /\allocated_through(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\data=heap_next l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(funded_published_vector_canonical receipt start en lower M B P S Enter Time)
as(q & u & bo & l & data & hp & -> & Root & Path & Name & Floor & Ptr & Words & Bo & Header & Room & Heap & Canonical).
destruct(published_vector_footprint receipt bo l data Bo Header ltac:(lia))as(Owned & Away & Sep).
set(frame:=published_vector_frame receipt bo l data)in *.
assert(Ready:funded_block_frame u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(published_vector_route receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder & At & To & Init).
destruct(prior_frame_at_first_system start builder en bo _ frame Owned M At To Init)
as(t & Seen & Rest & Global & Limit & _ & Field & HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem initialized_vector_at_first_system {F} receipt(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock en ->
exists t bo l data hp,reached Qz1d.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\gas_cell t bo(vector_offset receipt)=panSem.Word l /\
vector_words t l data 0 16 /\allocated_through(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp.
Proof.
intros M B P S At Time.
destruct(initialized_vector_canonical receipt start en lower M B P S At Time)as(t & bo & l & data & hp & H).
exists t,bo,l,data,hp;tauto.
Qed.
End Qz1b54.

Module Qz1b55.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.


Definition live_descriptor_vector {F}(s:state 64 F)(top l:word 64):=exists data n cap,
vector_words s l data n cap /\0<cap /\n<=cap /\w2n top<=w2n l /\
w2n l+24<=w2n data /\w2n data+8*cap<=w2n heap_limit.
Lemma live_vector_layout {F}(s:state 64 F)top l:live_descriptor_vector s top l ->vector_above s top l.
Proof. intros(data & n & cap & W & P & Size & Old & H & B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.


Theorem updated_descriptor_vector {F}(s z t:state 64 F)top l hp key e value rv:
mapped s ->heap_ptr_at s hp ->w2n l+24<=w2n hp<=w2n heap_limit ->live_descriptor_vector s top l ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z) in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
live_descriptor_vector t top l.
Proof.
intros M H (Low & Limit)(data & n & cap & Words & Pos & Size & Floor & Head & Top) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_log_header s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
assert(Layout:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n heap_limit).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard;
[apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P & N & Header & Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in *.
assert(Slot:has_word writer key slot)by(apply bind_same).
destruct(stored_word writer t (Var Local key)e slot value Slot Val Write)as(_ & _ & Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B & Len & K);unfold vector_words,gas_cell in *.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,frame_slot_offset in E by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
End Qz1b55.

Module Qz1b56.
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
Import Qz437 Qzdb Qz1 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz2c8 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd27.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7.
Import Qzd24 Qzcd3 Qzd25 Qzd26 Qzd28 Qz10d9 Qz10df Qzcd1 Qz196 Qz10c0 Qz10dc Qz10de Qzc7e Qzc82 Qz46 Qz39b Qz40a Qzc7d Qz1a2 Qz19d Qz191 Qz7f Qz4be Qz4bf Qz511 Qz248 Qz63 Qz162.
Import Qz159.
Import Qz1b4f Qz1b50 Qz10e0 Qz10bf Qzfe6 Qz112d Qz10dd Qz1877.
Import Qz4d Qz183.
Import Qz1b51 Qz1b54 Qz112e Qz1b55 Qz10da Qz1096.
Definition published_live_vector {F}(stable:bool)(s:state 64 F)bo top:=exists l,
leaf_table_slot s bo(list_slot_offset stable)l /\allocated_through(w2n l+24)(globals s) /\live_descriptor_vector s top l.
Theorem first_beacon_live_vectors {F}(start rows b wrapper:state 64 F)bo top:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1d.entry_call start first_system_site b ->reached Qz1d.entry_call start message_wrapper wrapper ->
forall stable,published_live_vector stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(first_beacon_vector_headers start rows b bo top M Rows Hp Name Range First)
as(logs & rls & Owner & L & R & LS & RS).
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
destruct(initialized_vector_at_first_system stable start wrapper 0 M B Pr Sv W (N.le_0_l _))
as(first & block & l & data & limit & Fst & _ & G & Ptr & Words & Credit & Old & Head & Room & _).
assert(first=b)by(exact(unique_beacon_call_state start first b (proj1 M) Fst First));subst first.
rewrite Owner in G;injection G as <-.
assert(Order:w2n top<=w2n l /\leaf_table_slot b bo(list_slot_offset stable)l).
{ destruct stable;cbn[list_slot_offset vector_offset]in *.
- rewrite(proj2 RS)in Ptr;injection Ptr as <-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as <-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h & H & Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End Qz1b56.

Module Qz1b57.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Theorem published_vector_after_push {F}stable (s z t:state 64 F)bo top pc ls rt rv value:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector stable s bo top ->
Qz7e.entry_call s(strlit "lst_push")(receipt_list_args stable)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(list_slot_name stable)rv(set_locals(locals s)z)in
eval writer(push_store_payload stable)=Some(ValWord value) ->evaluate(pushed_store stable,writer)=(None,t) ->
published_live_vector stable t bo top.
Proof.
intros M Bound Bo (l & (Dom & Ptr) & (hp & Heap & Low & Limit) & Live) Call Run writer Val Write.
destruct(receipt_push_entry stable s pc ls rt (proj1 M) Call)as(actual & Operand & -> & E);rewrite E in Run.
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(updated_descriptor_vector s z t top l hp _ _ value rv M Heap (conj Low Limit) Live Run Val Write)as New.
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Header & Head & End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(list_slot_offset stable))%w).
assert(Small:list_slot_offset stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:returning_log_slot s l(fun a=>a=cell)).
{ apply(log_slot_from_layout s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off & In & Eq)|(High & _)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & -> & Other).
destruct(Other cell eq_refl)as(Away & Before).
destruct(stored_word writer t (Var Local(list_slot_name stable))(push_store_payload stable)slot value (bind_same _ _ _) Val Write)as(_ & _ & Kept).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 _ M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Count Capacity Run)as(Hend & Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(store_keeps_bindings _ _ _ _ Write)as(_ & G);rewrite G;change(allocated_through(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End Qz1b57.

Module Qz1b58.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Definition raw_log_row :prog 64:=DecCall(list_slot_name false)One(strlit "lst_push")(receipt_list_args false)
(Seq(pushed_store false)log_index_step).
Definition raw_log_loop:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))raw_log_row.



Theorem raw_log_row_vector {F}(s t:state 64 F)bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->evaluate(raw_log_row,s)=(None,t) ->
published_live_vector false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz7e.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
pose proof(published_vector_after_push false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End Qz1b58.

Module Qz1b59.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Theorem raw_log_row_separated {F}(s t:state 64 F)bo l (P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_row,s)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo (Dom & Ptr) Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz7e.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(pushed_vector_storage_frame s z mid l P (list_slot_name false)(push_store_payload false) rv w M Live Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
Theorem raw_log_loop_separated {F}(s t:state 64 F)bo l (P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_loop,s)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
leaf_table_slot u bo 40 l /\vector_storage_frame u l P /\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Bu & S & V & Old) E;destruct(raw_log_row_separated u z bo l P Mu Bu S V E)as(New & Kept).
split;[exact(mapped_preserved _ _ _ _ E Mu)|split].
+ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ E);exact Bu.
+ split;[split|split].
* rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
* unfold gas_cell;rewrite Kept by exact Cell;exact(proj2 S).
* exact New.
* intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End Qz1b59.

Module Qz1b5a.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz1b59.
Definition receipt_vector_cells (bo stable:word 64):footprint:=fun a=>
a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off [0;8;16] /\a=(stable+n2w off)%w.
Definition separated_receipt_vectors {F}(s:state 64 F)bo top:=exists raw stable,
leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\live_descriptor_vector s top stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable).
Theorem raw_loop_preserves_both_vectors {F}(s t:state 64 F)bo top:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->separated_receipt_vectors s bo top ->
evaluate(raw_log_loop,s)=(None,t) ->separated_receipt_vectors t bo top /\published_live_vector true t bo top.
Proof.
intros M Bo (raw & stable & L & R & Live & Sep) Run.
set(P:=receipt_vector_cells bo stable)in *.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off [0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(raw_log_loop_separated s t bo raw P M Bo A L Sep Run)as(New & Kept).
assert(L':leaf_table_slot t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold gas_cell;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':leaf_table_slot t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold gas_cell;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Old & Head & End).
assert(After:live_descriptor_vector t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold vector_words,gas_cell;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp & buf & k & c & Heap & Words & Positive & Fits & Header & (Space & Limit) & Safe).
exists hp;split;[exact Heap|].
destruct(Safe _ (H 16 ltac:(cbn;auto)))as(Last & _).
rewrite frame_slot_offset in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End Qz1b5a.

Module Qz1b5b.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz1b59.
Import Qz1b5a.
Lemma transport_vector_frame {F}(s t:state 64 F)l P hp:
vector_storage_frame s l P ->heap_ptr_at s hp ->allocated_through(w2n hp)(globals t) ->
(forall off,List.In off [0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
vector_storage_frame t l P.
Proof.
intros (old & data & n & cap & H & (B & N & C) & Pos & Size & Head & End & Sep) Heap
(last & Hp & Gain & Limit) Keep.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold vector_words,gas_cell;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & Disj);split;[lia|exact Disj].
Qed.
End Qz1b5b.

Module Qz1b5c.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Definition raw_push_mark(p:prog 64):=match p with
|DecCall k _ f [panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _] _=>
bool_decide(k=strlit "slot") && bool_decide(f=strlit "lst_push") &&
bool_decide(name=strlit "bo") && bool_decide(off=n2w 40)
|_=>false end.
Definition raw_log_tail:=match receipt_encoding_suffix with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:
forallb(excluded_entry raw_push_mark outside_transaction)(functions guestAst)=true /\
excludes_site raw_push_mark outside_transaction raw_log_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma inside_raw_row {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_log_head {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->reached raw_log_loop s q u ->raw_push_mark q=true ->
published_live_vector false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(inside_raw_row (dec_clock s) u q (proj1 M) Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M) _ (raw_log_row_vector (dec_clock s) z bo top M Bound Bo Live Run) Next eq_refl);
rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Definition raw_log_prefix:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq zero_log_index(Seq raw_log_loop raw_log_tail))).
Local Example raw_prefix_shape:receipt_encoding_suffix=raw_log_prefix. Proof. reflexivity. Qed.
Local Opaque raw_log_tail.
Theorem raw_vector_from_suffix_entry {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->reached receipt_encoding_suffix s q u ->raw_push_mark q=true ->
published_live_vector false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold raw_log_prefix in At.
do 2 (destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];
inversion E;subst;clear E At;rename Next into At).
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(excluded_reach _ _ (proj1 raw_push_closed) zero_log_index x q u (proj1 M) eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(zero_log_index,_)=(None,_) |- _=>destruct(assignment_state _ _ _ _ W)as(newval & _ & Eq);subst end.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(p & st & Edge & More)];[subst q;discriminate Mark|];inversion Edge;subst.
+ lazymatch type of More with reached _ ?x _ _=>exact(reached_raw_log_head x u q bo top M Bound Bo Live More Mark)end.
+ exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(excluded_reach _ _ (proj1 raw_push_closed) raw_log_tail z q u (child_code p x _ z (proj1 M) Edge) (proj2 raw_push_closed) More);congruence end.
Qed.
End Qz1b5c.

Module Qz1b5d.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Theorem stable_copy_loop_prior_words {F}(s t:state 64 F)data:
mapped s ->stable_cursor s data ->evaluate(stable_copy_loop,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u /\stable_cursor u data /\globals u=globals s /\
forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(normal_while_invariant P _ stable_copy_body eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z (Mu & C & G & Old) E;split;[exact(mapped_preserved _ _ _ _ E Mu)|split;[exact(stable_copy_progress u z data Mu C E)|]].
destruct(seq_done _ _ _ _ E)as(mid & Put & Step);destruct(assignment_state _ _ _ _ Step)as(v & _ & ->).
split;[change(globals mid=globals s);rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite <-(Old a A).
destruct C as(i & Ptr & Ix & Bound).
refine(store_above u mid _ _ (data+n2w(i*8))%w (w2n data) Mu (log_index_value u _ data i Ptr Ix) _ Put a ltac:(lia)).
rewrite frame_slot_offset by exact Bound;lia.
Qed.
Import Qzfe7 Qzfe8 Qz172.
Theorem stable_copy_after_factory {F}(s z len zero t:state 64 F)hp ls rv read:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(stable_length_write,writer)=(None,len) ->eval len stable_ptr_read=Some read ->
evaluate(zero_log_index,set_var(strlit "stable_lp")read len)=(None,zero) ->
evaluate(stable_copy_loop,zero)=(None,t) ->
allocated_through(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(heap_list_vector_storage (set_locals ls(dec_clock s)) z hp rv (proj1 M) H Limit Run)
as(esz & cap & Width & Count & Stop & Span & -> & Header & Base & Eight & Sixteen).
set(data:=heap_next hp(n2w 24))in *;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(mapped_preserved _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(mapped_preserved _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply increment_eval;apply bind_same).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=store_above writer len _ _ _ (w2n hp+8) Mz Addr ltac:(lia) Put).
assert(L:has_word len(strlit "stable_logs")hp)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));apply bind_same).
assert(B:gas_cell len hp 0=panSem.Word data).
{ unfold gas_cell;rewrite Away;[exact Base|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(list_field_value len _ hp 0 data read L B Read)as ->.
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in *.
assert(Cursor:stable_cursor en data)by(exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]).
destruct(stable_copy_loop_prior_words en t data Ml Cursor Loop)as(G & Old).
split.
- rewrite G;change(allocated_through(w2n hp)(globals len));rewrite(proj2(store_keeps_bindings _ _ _ _ Put)).
exists(heap_next data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(fresh_list_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M H Limit A Run).
Qed.
End Qz1b5d.

Module Qz1b5e.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.

Import Qz1b5d Qz1b5c Qz51 Qz4bf.
Definition stable_push_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rl") && bool_decide(f=strlit "lst_push")
|_=>false end.
Definition stable_push_rest:=match raw_log_tail with
|Dec _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ tail)))))))=>tail
|_=>Skip end.
Definition stable_cap_guard:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))
(Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(list_slot_name true)One(strlit "lst_push")(receipt_list_args true)stable_push_rest.
Definition stable_factory_tail:=Seq stable_length_write(Dec(strlit "stable_lp")One stable_ptr_read(Seq zero_log_index(Seq stable_copy_loop stable_site))).
Definition stable_factory_args:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition stable_factory:=DecCall(strlit "stable_logs")One(strlit "lst_new")stable_factory_args stable_factory_tail.
Definition stable_tail_shape:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq stable_cap_guard stable_factory).
Local Example tail_shape:raw_log_tail=stable_tail_shape.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:
forallb(excluded_entry stable_push_mark outside_transaction)(functions guestAst)=true /\
excludes_site stable_push_mark outside_transaction stable_push_rest=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque stable_push_rest.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_site s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply excluded_body;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac first_edge Path Edge Tail Mark :=
let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(p & v & Edge & Tail)];[rewrite <-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark :=
lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;
let Off:=fresh in assert(Off:excludes_site stable_push_mark outside_transaction p=true)by reflexivity;
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) p s q t C Off Path);congruence end.
Theorem stable_push_after_copy {F}(s u:state 64 F)q hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reached raw_log_tail s q u ->stable_push_mark q=true ->
allocated_through(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold stable_tail_shape in At.
first_edge At E1 P1 Mark.
first_edge P1 E2 P2 Mark;[dead_stable P2 (proj1 M) Mark|].
match goal with Run:evaluate(stable_cap_guard,?x)=(None,?y) |- _=>
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) stable_cap_guard eq_refl x y None (proj1 M) Run)as Keep;
change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;
assert(My:mapped y)by(exact(mapped_preserved _ _ _ _ Run M));
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact H)end.
unfold stable_factory in P2;first_edge P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>
assert(Off:excludes_site stable_push_mark outside_transaction body=true)by(eapply excluded_body;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) body x q u (child_code _ _ _ _ (proj1 My) E3) Off P3);congruence end.
- match goal with Ent:Qz7e.entry_call ?y (strlit "lst_new") _ ?body _ _ |- _=>
destruct Ent as(vs & _ & L & _);assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity);
pose proof(mapped_body y _ _ _ _ _ _ _ _ (proj1 My) Fn L)as -> end.
assert(C3:=child_code _ _ _ _ (proj1 My) E3).
unfold stable_factory_tail in P3;first_edge P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=child_code _ _ _ _ C3 E4).
first_edge P4 E5 P5 Mark.
assert(C5:=child_code _ _ _ _ C4 E5).
first_edge P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=child_code _ _ _ _ C5 E6).
first_edge P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _ (child_code _ _ _ _ C6 E7) P7 Mark).
match goal with R:evaluate(function_body guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),
S:evaluate(stable_length_write,_)=(None,?st), V:eval ?st stable_ptr_read=Some ?read,
Z:evaluate(zero_log_index,_)=(None,?zero), Loop:evaluate(stable_copy_loop,?zero)=(None,?last) |- _=>
destruct(stable_copy_after_factory y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit & W);
split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity] end.
Qed.
End Qz1b5e.

Module Qz1b5f.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz1b59.
Import Qz1b5a.
Definition receipt_vector_storage {F}(s:state 64 F)bo top:=
published_live_vector false s bo top /\separated_receipt_vectors s bo top.
Definition receipt_header_cells (bo raw stable:word 64):footprint:=fun a=>
receipt_vector_cells bo stable a \/exists off,List.In off [0;8;16] /\a=(raw+n2w off)%w.
Lemma raw_vector_from_storage {F}(s:state 64 F)bo top raw P:
leaf_table_slot s bo 40 raw ->w2n top<=w2n raw ->vector_storage_frame s raw P ->
published_live_vector false s bo top.
Proof.
intros LS Old (hp & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem transfer_receipt_vector_storage {F}(s t:state 64 F)bo top hp:
receipt_vector_storage s bo top ->heap_ptr_at s hp ->allocated_through(w2n hp)(globals t) ->
memaddrs t=memaddrs s ->
(forall raw stable,leaf_table_slot s bo 40 raw ->leaf_table_slot s bo 72 stable ->
forall a,receipt_header_cells bo raw stable a ->memory t a=memory s a) ->
receipt_vector_storage t bo top.
Proof.
intros ((p & PSlot & _ & d & k & c & _ & _ & _ & Floor & _) &
(raw & stable & L & R & Live & (old & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep))) H
(last & Hp & Gain & Limit) Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(gas_cell s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
specialize(Frame raw stable L R).
assert(B40:receipt_header_cells bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:receipt_header_cells bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':leaf_table_slot t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold gas_cell;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':leaf_table_slot t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold gas_cell;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) -> vector_words s l buf num capacity ->vector_words t l buf num capacity).
{ intros l buf num capacity Which (B & N & C).
assert(Keep:forall off,List.In off [0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold vector_words,gas_cell;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:vector_storage_frame t raw(receipt_vector_cells bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & D);split;[lia|exact D]. }
split;[exact(raw_vector_from_storage t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf & num & capacity & W & Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma receipt_header_cells_range {F}(s:state 64 F)bo top hp raw stable:
receipt_vector_storage s bo top ->heap_ptr_at s hp ->leaf_table_slot s bo 40 raw ->leaf_table_slot s bo 72 stable ->
forall a,receipt_header_cells bo raw stable a ->
(exists off,List.In off [40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros ((pub & Ptr & _ & d & k & c & _ & _ & _ & Floor & _) &
(r & l & RR & RL & Live & (old & data & n & cap & H & Words & Pos & Size & Head & End & Sep))) Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(gas_cell s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
destruct Live as(sd & sn & sc & SW & SP & SS & StableOld & SH & SE).
assert(Member:receipt_vector_cells bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd & _);rewrite frame_slot_offset in StableEnd by(pose proof(w2n_lt sd);lia).
intros a [[->|[->|(off & In & ->)]]|(off & In & ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia.
Qed.
End Qz1b5f.

Module Qz1b60.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz1b5a Qz1b5b.
Import Qz1b5c Qz1b5e.
Import Qz1b5f Qz149d Qzc77 Qz316 Qz31b Qz319 Qz4b2.
Import Qz249 Qz2a0.
Import Qz1057 Qz465 Qz8c Qz82e.
Lemma returned_tail_with_frame {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qz8c.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End Qz1b60.

Module Qz1b61.
Import Qz31f Qz2ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b30 Qz1b36 Qz13ae Qz1b33 Qz2ee Qz1d Qz19d Qz7e Qz100d Qz1738 Qz46b Qzd8b Qz2f5 Qz1a3 Qz1250 Qz17 Qz3 Qz5 Qze5.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.




Import Qz13af Qz1b35 Qz1b34.
Lemma emitter_append_live input ctxt s0 k en x q args ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1d.entry_call start emitter en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
reached emitter en q x ->calls_here q(strlit "log_append")args ->fresh_logs_above x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(path_code _ _ C _ _ Entered)as Ce.
destruct(reached_emit_before_append en x q args Ce At Here)as(test & Before & MarkTest).
apply(fresh_log_fields_memory_frame en x ev a Fr Fresh);intros cell Above.
destruct(reached_emitter_payload_prefix input ctxt s0 k en test x cell D C Entered ltac:(lia) Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(path_code _ _ C _ _ Start)as Code.
pose proof(emitter_payload_append_is_plain st x test Code Path MarkTest)as Append.
rewrite(Qz1b36.emit_suffix_prefix_keeps_cell input ctxt s0 k Qz1d.entry_call start st log cell test x D
(reached_root _ _) Start Code Named Fits ltac:(lia) Path Append),Prefix;reflexivity.
Qed.

Theorem emitter_first_append_layout input ctxt s0 k p en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1d.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->fresh_logs_above en ev a ->
scratchStart<=w2n a ->
first_append_layout en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(reached_trans _ _ _ _ _ _ To(lreach_reached _ _ _ _ At))as Site.
pose proof(path_code _ _ C _ _ Root)as Cp;pose proof(path_code _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=lreach_reached _ _ _ _ At).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Entered.
pose proof(path_code _ _ C _ _ Entered)as Ce.
pose proof(emitter_append_live input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
pose proof(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w & -> & Read & E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log & _ & _ & Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.

Import Qz2f0 Qzf0b Qz18a4 Qz18a3 Qz22.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.



Theorem initialized_emitter_log input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word64->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
reached Qz1d.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->fresh_logs_above en ev a ->
scratchStart<=w2n a ->
reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t /\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as At.
refine(registered_transfer_log en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret (path_mapped _ _ _ _ M At) Init Own Room Before _ _ Run).
- apply(reached_global_word _ _ _ _ _ At);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D system_word).
- exact(emitter_first_append_layout input ctxt s0 k p en ev a D (proj1 M) Root To Ev Fr Fresh Low).
Qed.
End Qz1b61.

Module Qz1b62.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1d Qz5 Qz17 Qz7e Qz1bf Qz865 Qz869 Qz62f Qz5f Qz2f4 Qz441 Qz43c Qz2f9 Qz431 Qz3 Qz31f.
Open Scope N_scope.
Definition append_arena_observer(p:prog 64):=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
|_=>false end.
End Qz1b62.

Module Qz1b63.
Import Qz31f Qz2ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b30 Qz1b36 Qz13ae Qz1b33 Qz2ee Qz1d Qz19d Qz7e Qz100d Qz1738 Qz46b Qzd8b Qz2f5 Qz1a3 Qz1250 Qz17 Qz3 Qz5 Qze5.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.




Import Qz13af Qz1b35 Qz1b34.
Import Qz1b61.

(* Every scratch cell is unchanged from the emitter entry to its log_append site. *)
Lemma emitter_prefix_scratch input ctxt s0 k en x q args a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1d.entry_call start emitter en ->scratchStart<=w2n a ->
reached emitter en q x ->calls_here q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(path_code _ _ C _ _ Entered)as Ce.
destruct(reached_emit_before_append en x q args Ce At Here)as(test & Before & MarkTest).
destruct(reached_emitter_payload_prefix input ctxt s0 k en test x a D C Entered Low Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(path_code _ _ C _ _ Start)as Code.
pose proof(emitter_payload_append_is_plain st x test Code Path MarkTest)as Append.
rewrite(Qz1b36.emit_suffix_prefix_keeps_cell input ctxt s0 k Qz1d.entry_call start st log a test x D
(reached_root _ _) Start Code Named Fits ltac:(lia) Path Append),Prefix;reflexivity.
Qed.
End Qz1b63.

Module Qz1b64.
Import Qz1aea.
Import Qz31f Qz2ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b30 Qz1b36 Qz13ae Qz1b33 Qz2ee Qz1d Qz19d Qz7e Qz100d Qz1738 Qz46b Qzd8b Qz2f5 Qz1a3 Qz1250 Qz17 Qz3 Qz5 Qze5.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz1b40 Qz82e Qz1b60 Qz1057 Qz464 Qz123 Qz51 Qz123d Qz63 Qz50 Qz8c Qz2a0 Qz18a Qzc Qz10 Qz1961 Qzd8a Qz13ae Qz1b61 Qz2f4 Qz5dc Qz5da Qz31a Qz316 Qz5dd Qz12c9 Qz78e Qz40a Qz1b2c Qz1b62.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append_mg {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory_globals t=memory_globals en \/exists x body ls rt v z,reached emitter en log_site x /\
Qz7e.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory_globals t=memory_globals z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(memory_globals last=memory_globals z');exact(f_equal memory_globals Back)]].
Qed.

Import Qz46 Qzdb Qz1 Qz162 Qz4b Qz352.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz1b63 Qz1b09 Qz1b1a Qz1b04 Qz1b00 Qz17 Qz1b61 Qz40a.
(* The transfer-log emitter keeps a scratch-resident full packet of the active frame. *)
Theorem emitter_keeps_packet input ctxt s0 k en t ev rec hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(full_packet_frame en t ev rec Pk(mapped_addrs en t Me(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
pose proof(full_log_append(set_locals ls(dec_clock x)) z ev rec entry h v Px Mx Fr Ptr (proj2 Bound) Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(full_packet_frame z t ev rec Pz(mapped_addrs z t(mapped_preserved _ _ _ _ Ex Mx)(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.

Import Qz1afc Qz1adc Qz1ada Qz39b Qz1b03 Qz46 Qzdb Qz1afd Qz1af6 Qz10a8.
(* log_append keeps the operand bank fields ev+8 and ev+232 of a frame with a full packet. *)
Lemma log_append_keeps_bank_fields {F}(s t:state 64 F) ev rec entry cursor rv i:
full_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) M Fr Hp Lim E Log I Run.
set(P:=fun a=>deletion_log_cells s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:owned_merge_log s ev P).
{ destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x [D|[->| ->]] W;[exact(Disj x D W)| |];
destruct W as[(j & J & E2)|(Lo & Hi)];
try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite frame_slot_offset in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Off in Lo,Hi by lia;lia. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity) OwnP E Log Run)as(_ & Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.

Theorem emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp rv i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(log_append_keeps_bank_fields(set_locals ls(dec_clock x)) z ev rec entry h v i Px Mx Fr Ptr (proj2 Bound) Name Log I Ex).
exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.

Import Qz1b00.
(* log_append keeps the deletion cells (with both handles) of a frame with a full packet. *)
Lemma log_append_keeps_dl {F}(s t:state 64 F) ev rec entry cursor rv tab a:
full_packet s ev rec ->gas_cell s ev 136=panSem.Word tab ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->deletion_log_cells s tab ev a ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0 & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,deletion_log_cells s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b [->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv (deletion_log_cells s tab ev) M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(_ & Keep).
exact(Keep a A).
Qed.

Theorem emitter_keeps_dl input ctxt s0 k en t ev rec hp rv tab a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->
gas_cell en ev 136=panSem.Word tab ->deletion_log_cells en tab ev a ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,deletion_log_cells en tab ev b ->owned_packet_cell en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,owned_packet_cell en ev c ->memory x c=memory en c)
by(intros c C;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- exact Pre. }
assert(Tx:gas_cell x ev 136=panSem.Word tab)by(unfold gas_cell in *;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0 & keys & nodes & ord & cap & size & stride & P136 & _ & Order & _).
rewrite T in P136;injection P136 as <-;pose proof Order as(_ & _ & _ & _ & Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(deletion_cells_transfer en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(log_append_keeps_dl(set_locals ls(dec_clock x)) z ev rec entry h v tab a Px Tx Mx Fr Ptr (proj2 Bound) Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End Qz1b64.

Module Qz1b65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1840 Qz31a Qz316 Qz5dd Qz78e Qz7e Qz2f4 Qz1247 Qz40a Qz45b Qz17.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_heap_checks:
(check_marks [] (bodyof(strlit "move_ether"))=true /\writes_other_heap (bodyof(strlit "move_ether"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "move_ether"))=true) /\
(check_marks [] (bodyof(strlit "run_precompile"))=true /\writes_other_heap (bodyof(strlit "run_precompile"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "run_precompile"))=true) /\
(check_marks [] (bodyof(strlit "emit_transfer_log"))=true /\writes_other_heap (bodyof(strlit "emit_transfer_log"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma finish_resumes (r:option(result 64)):finish_or_error r ->heap_resumes r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.

(* Each prologue writer call keeps the heap floor. *)
Theorem prologue_writer_heap_floor {F}(u t:state 64 F) f args body ls rt r low:
code u=guest_table ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->
Qz7e.entry_call u f args body ls rt ->allocated_through low(globals u) ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->allocated_through low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1 & W1 & X1) & (M2 & W2 & X2) & (M3 & W3 & X3)).
destruct Name as[->|[->| ->]];
[exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M1 W1 X1 Init Run(finish_resumes r Flow))
|exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M2 W2 X2 Init Run(finish_resumes r Flow))
|exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M3 W3 X3 Init Run(finish_resumes r Flow))].
Qed.
End Qz1b65.

Module Qz1b66.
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




Import Qz1403.
Definition unplaced_iteration {F}(s t:state 64 F) k:=
cleanup_step s t k \/exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\extended_bank_byte(w2n b)=false.

Lemma placed_step_observations {F}(s t:state 64 F) ev rec k:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k \/(executing_stack_state t ev rec /\observed_equal s t ev rec).
Proof.
intros M Fr Gap Live (hp & fp & sp & (Hp & _) & _ & Hi & _) Run Work.
destruct(frame_iteration_split s t k (proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[left;now left|].
destruct(extended_bank_byte(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) C Fetch M Fr (executing_stack_floor s ev rec Live) Gap Hp Hi Live Call)as(Next & Keep).
right;split;[exact(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next)|].
intros a W;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Keep a W).
Qed.
End Qz1b66.

Module Qz1b67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz83a Qz843 Qz96c Qz96b Qz13a3 Qz5f Qz6d1 Qz4ac Qzedb Qz1219 Qze5 Qz46 Qzdb Qz2cd Qz4c Qz50.
Open Scope N_scope.
Definition parked_bank (m:repair_memory)(ev rec:word 64) tail:=
suspended_bank_check m ev rec tail && (scratchStart<=?w2n(load_table m ev 8)).
Fixpoint parked_banks (m:repair_memory)(fs:list(word 64*word 64)):bool:=
match fs with []=>true |(ev,rec)::tail=>parked_bank m ev rec tail && parked_banks m tail end.

Lemma nested_ancestor_frames root stack fs:
nested_frames root stack fs ->match fs with []=>False |(ev,rec)::tail=>
forall p r,List.In (p,r)tail ->w2n ev+280<=w2n p /\frame_record p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u []|].
destruct(nested_frame_geometry _ _ _ N)as((Fp & Sep & _) & _).
intros q u [Eq|In];[injection Eq as <- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High & Fq);split;[lia|exact Fq].
Qed.

Lemma parked_banks_transfer m m' fs:
(forall p r,List.In(p,r)fs ->forall i,List.In i [8;16;232] ->load_table m' p i=load_table m p i) ->
parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn [parked_banks]].
assert(H:forall i,List.In i [8;16;232] ->load_table m' p i=load_table m p i)by(intros;apply(Same p r);cbn;auto).
unfold parked_bank,suspended_bank_check;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.

Lemma parked_banks_observed {F}(s t:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t) tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply parked_banks_transfer;intros p r In i I.
destruct(nested_ancestor_frames _ _ _ Nest p r In)as(High & _ & End & _).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold load_table;rewrite Keep;[reflexivity|lia].
Qed.




Import Qz13cf Qzef9.
Lemma park_active_bank {F}(s:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->placed_stack s ev ->bank_excludes_record s ev rec ->
parent_push_fits s ev ->parked_bank(memory s)ev rec tail=true.
Proof.
intros Nest (b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & Stack)
(base & cap & top' & B' & C' & T & Order & Side) Space.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold parent_push_fits,cell_nat in Space;rewrite H,C in Space;cbn in Space.
destruct(active_bank_from_fields s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_ & _ & Paid).
unfold parked_bank;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(gas_cell s ev 8)));rewrite B;exact Floor.
Qed.
Lemma parked_banks_above {F}(s t:state 64 F) root stack ev rec tail floor:
nested_frames root stack ((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply parked_banks_transfer;intros p r In i I.
assert(High:floor<=w2n p /\frame_record p).
{ destruct In as[Eq|In];[injection Eq as <- <-;split;[exact Low|exact(proj1(proj1(nested_frame_geometry _ _ _ Nest)))]|].
destruct(nested_ancestor_frames _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High & _ & End & _);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1b67.

Module Qz1b68.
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

Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Definition banked_launch_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack ((ev,rec)::tail) /\
spill_chain s ev rec ((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true.
Lemma banked_head_allocated {F}(start s:state 64 F):banked_launch_head start s ->allocated_launch_head start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & _);exists ev,rec,tail,root,stack;auto. Qed.

Lemma singleton_banked {F}(start s:state 64 F):root_structure s ->allocated_launch_head start s ->banked_launch_head start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch).
destruct(proj1 S)as(Ev & Cur & _);unfold active_child in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s p r _ Ch _ (spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.

Lemma banked_tick {F}(start s:state 64 F):banked_launch_head start s ->banked_launch_head start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks).
destruct(preserve_driver_chains start s (dec_clock s) root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia) ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.

Theorem placed_step_keeps_banks {F}(start s t:state 64 F) k:
mapped s ->banked_launch_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
(unplaced_iteration s t k ->banked_launch_head start t) ->banked_launch_head start t.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks) Arena Run Work Rest.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch (evaluate_clock _ _ _ _ Run) Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.

Lemma child_has_parked_bank {F}(start s:state 64 F) child rec parent prev tail:
banked_launch_head start s ->current_chain s child rec ((parent,prev)::tail) ->
parked_bank(memory s)parent prev tail=true.
Proof.
intros(ev & r & older & root & stack & Live & Nest & Spill & Launch & Banks)(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold active_child in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.

Definition banked_prefixes {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
forall head x,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->banked_launch_head start x.

Lemma banked_allocated_prefixes {F}(start:state 64 F):banked_prefixes start ->allocated_driver_prefixes start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(banked_head_allocated start pre(All lower U P head pre At Prefix On Cut)). Qed.
End Qz1b68.

Module Qz1b69.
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
Import Qz13be Qz13a3 Qz2e4.
(* The safety of a saved pair belongs to the allocation that captured it.
   After a pop only the resumed parent's three cells have to survive. *)
Lemma executing_launch_words {F}(start s:state 64 F) lower rec:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->lower<=clock s ->
launched_record start s rec ->saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true.
Proof.
intros M Base U P Cut (sp & fp & S & Fm & Site).
destruct(narrow_pair_history Qz1d.entry_call start (lower+1)(clock s+1) ltac:(lia) U P)as(U' & P').
destruct(paired_launch_words start s sp fp M Base U' P' Site)as(End & Al & Order).
unfold load_table;change(saved_words_check(theWord(gas_cell s rec 48))(theWord(gas_cell s rec 56))=true).
rewrite S,Fm;change(saved_words_check sp fp=true);unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;auto.
Qed.

Theorem executing_resumed_parent {F}(start s t:state 64 F)lower root stack child rec parent prev tail:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
lower<=clock s ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail) ->
launch_chain start s root prev stack ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
(forall i,List.In i [16;48;56] ->gas_cell t prev i=gas_cell s prev i) ->executing_record t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _ ((parent,prev)::tail) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as((Fr & Gap & Rest) & _) end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:frame_record child |- _=>destruct H as(Low & _)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold load_table;change(saved_words_check(theWord(gas_cell t prev 48))(theWord(gas_cell t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(executing_launch_words start s lower prev M Base U P Cut);assumption.
Qed.
End Qz1b69.

Module Qz1b6a.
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
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2.
Import Qz2ba Qz17.
Import Qzeec.

Import Qzeed Qz4d0 Qzc2c Qz1a2 Qz946 Qz31c Qz1a3 Qz7e Qz50 Qz44b Qz449.
(* Publish the capture and the parent link in the same frame_start entry at which
   older frames are preserved. *)
Theorem publish_resume_capture {F} root (start s t:state 64 F) rec parent prev kind msg sp fp ret:
reached root start after_open s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent prev kind msg ->has_word s(strlit "child_mark")sp ->
has_word s(strlit "child_mem_mark")fp ->scalar_locals s(strlit "csnap"::resume_args) ->
launched_pair start s sp fp ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\
clock t<=clock final /\clock final<=clock entry<=clock s /\globals entry=globals s /\frame_link entry rec parent prev kind msg /\launched_record start entry rec /\
(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path M Cur (Parent & Prev & Kind & Msg) Mark Mem Keys Launch Run.
assert(Path0:reached after_open s resume_setup s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold after_open in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(binding_returns_with_clock after_open s s t _ _ _ _ _ ret Path0 Bound)
as(vs & b & ls & sh & v & mid & last & Args & Lookup & _ & Call & Here & Tail & End & _).
pose proof(returning_bind_shape _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;
destruct(_ <=? 32)in Call;try discriminate Call;injection Call as _ <-.
set(u:=set_var (strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s))))) in *.
assert(Ks:forall off key,List.In(off,key)resume_fields ->off<104 /\exists x,has_word u key x).
{ intros off key I;cbn[resume_fields List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with |-exists _,has_word _ ?k _=>destruct(Keys k ltac:(cbn[resume_args List.map List.In];intuition))as(x & X);exists x end;
unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_resume_record_frame after_open s resume_fields u last rec ret Here M Cur Ks Tail)
as(entry & final & out & Site & Me & Ge & Fields & Keep & Body & Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->gas_cell entry rec i=gas_cell s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with |-gas_cell _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(path_clock_bound _ _ _ _ Site). }
exists entry,final,out;split;[exact(reached_trans _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold gas_cell in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold frame_link;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p & site & args & Visit & Called & Cut & Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal (@memory_globals F) End) Last))).
Qed.
End Qz1b6a.

Module Qz1b6b.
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

Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import Qz1b68 Qz1b1c Qz1965 Qzeed Qz1b69 Qz44b Qz150.
Import Qzd8e Qzed0.
Import Qz1b24 Qz1b1d Qz1b25 Qz351 Qz4ac Qzee9 Qz440 Qz2f4 Qz444 Qz117c Qz45f Qz51 Qz322 Qz942 Qz2ee.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1b6b.

Module Qz1b6c.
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

Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import Qz1b68 Qz1b1c Qz1965 Qzeed Qz1b69 Qz44b Qz150.
Import Qz1b6a Qz449 Qz2b9 Qz31c Qz946.
Import Qzd8e Qzf5b Qzee0 Qza8 Qz198 Qz49 Qz46 Qz51 Qz5f.
Import Qz1b6b Qz1b24 Qz1b25 Qz467 Qz466 Qz45f Qz464 Qz52 Qz31f Qz461 Qz1919 Qz2ee.
Lemma prologue_writer_cell {F}(en z:state 64 F)a lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz7e.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->
memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,memory_globals t=memory_globals u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z (reached_root _ _) eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Qz1b6c.

Module Qz1b6d.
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

Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import Qz1b68 Qz1b1c Qz1965 Qzeed Qz1b69 Qz44b Qz150.
Import Qz1b6a Qz449 Qz2b9 Qz31c Qz946.
Import Qzd8e Qzf5b Qzee0 Qza8 Qz198 Qz49 Qz46 Qz51 Qz5f.
Import Qz1b6b Qz1b24 Qz1b25 Qz467 Qz466 Qz45f Qz464 Qz52 Qz31f Qz461 Qz1919 Qz2ee.
Import Qz1b6c Qz17.

(* Any invariant stable under equal memory/globals survives the prologue, given every mutating call keeps it. *)
Lemma prologue_writer_inv {F}(en z:state 64 F)(P:state 64 F->Prop) lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall u t,memory_globals t=memory_globals u ->P u ->P t) ->P en ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz7e.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->P u ->
P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia) Prev).
}
apply(Plan en rr z (reached_root _ _) Init Run);destruct rr;[exact Flow|contradiction].
Qed.

(* Lift a memaddrs-sensitive predicate to one stable under equal memory/globals, via mapped. *)
Definition mapped_lift {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,memory_globals y=memory_globals x ->mapped y ->Q y.
Lemma mapped_lift_frame {F}(Q:state 64 F->Prop) u t:memory_globals t=memory_globals u ->mapped_lift Q u ->mapped_lift Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma mapped_lift_get {F}(Q:state 64 F->Prop) x:mapped x ->mapped_lift Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End Qz1b6d.

Module Qz1b6e.
Import Base.
Import list.
Import panLang.
Import panSem.
Import Qz4b3 Qz1698 Qz39b Qz16b3 Qz461 Qz4b2 Qz464 Qz52 Qz51 Qzfcc SiteEm Qz45f Qz45b Qz7e Qz19d Qz5 Qz3 Qz1247 Qz31f.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb portable_precompile(callees p))
(invariant_sites pure_statement precompile_dispatch)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_keeps_assertion {F}(en t:state 64 F) r (frame:heap_assertion):
code en=guest_table ->
(forall site s f args body ls rt,
In site(invariant_sites pure_statement precompile_dispatch) ->
reached precompile_dispatch en site s ->calls_here site f args ->
portable_precompile f=true ->Qz7e.entry_call s f args body ls rt ->
forall a,cells frame a ->invocation_cell_post a s body ls) ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:preserves_phrase precompile_dispatch en P precompile_dispatch).
{ refine(checked_sites_sound precompile_dispatch en P Same pure_statement precompile_callee_quote
precompile_dispatch complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s u o
(path_code _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:portable_precompile f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t (reached_root _ _) Own Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Qz1b6e.

Module Qz1b6f.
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
Import Qz16ae Qz1245 Qz16a2.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fourth batch: pre_blake2f, closed with the interval-aware checker (ProvCheckI): signed i<8/16 loops give the indexed
   destinations h+i*8, m+i*8, out+i*8; blake2b_f has the explicit span h:64; blake2_g has the parameter interval
   contracts a,b,c,d in [0,15] (all call sites pass constants), so pa..pd = b2_v+a*8.. get the room 128-120=8.
   No new summarized calls and no new startup span: b2_v 128 is in statT. *)
Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S [].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f") then[(1%nat,64)] else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g") then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))] else [].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp [] [] [] [] (bodyof b2R)=true /\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true /\
root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque [b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma b4_fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed4_byte b0 e0 de dv(s:state 64 F) dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 de dv s dst). Qed.
Theorem closed4_wcall b0 e0 q(s:state 64 F) f args:act isW3(bodyof b2R)start b0 e0 q s ->calls_here q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 q s f args). Qed.


End Closed4.
End Qz1b6f.

Module Qz1b70.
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
Import Qz16ae Qz1245 Qz16a2 Qz16a3.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fifth batch: pre_alt_bn128_add, pre_alt_bn128_mul and pre_alt_bn128_pairing_check, closed with ProvCheckA.
   - Field-size contract alternatives: every function whose first parameter is fld is checked for fld in {1,2,12}
     (Fp, Fp2, Fq12; all entry points pass these literals), with its written point/element parameter spanning
     96*fld (out, else pt) or 32*fld (d, num, den).
   - Explicit spans where inference is too weak: fq12_reduce t:544, fq12_frob d:384.
   - Summarized calls beyond batch 3: bn254_init (requirement-free; its guarded summary is on lead) and fq12_inv
     (requirement d+384; its writers are covered by lead's EuclidUpdateFootprint/allocation/rotation modules).
   - Statics: statT ++ [bn_gamma 384; bn_expw 352] (installed by bn254_init in main's startup); okG over this table at
     reached states is the hypothesis HGB. *)
Definition isWB f:=isW3 f || bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init") then Some [] else
if bool_decide(f=strlit "fq12_inv") then match args with [d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000 [] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5 [].
Definition nTB:=iter3 30 nSB [].
Definition hasfld f:=match Qz1242.params f with (k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with []=>None|(y,_)::r=>if bool_decide(y=x) then Some n else pidx r x(S n) end.
Definition pnames f:=map fst(Qz1242.params f).
Definition wrooms(f:funname):list(varname*N):=
if memb(strlit "out")(pnames f) then[(strlit "out",3)] else if memb(strlit "pt")(pnames f) then[(strlit "pt",3)]
else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):=
(flat_map(fun p=>match pidx(Qz1242.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[] end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r))closed5=true /\
forallb(fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque [nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup/runtime obligation (lead: statT ++ bn_workspace_spans at every reached state). *)
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma b5_root:chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma b5_fall f:memb f nSB=true ->fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma okH5:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed5_byte b0 e0 de dv(s:state 64 F) dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 de dv s dst). Qed.
Theorem closed5_wcall b0 e0 q(s:state 64 F) f args:act isWB(bodyof r)start b0 e0 q s ->calls_here q f args ->isWB f=true ->
exists ie rs,iok ie s /\wreqB f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 q s f args). Qed.


End Closed5.
End Qz1b70.

Module Qz1b71.
Import Qz16ba.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16ae Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 ShaEffect RmdEffect Qzb2d Qzb30 Qz16be Qz944 Qz945 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz16b3 Qze5 Qzee1 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz4b Qz162 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>standard_precompile_helper f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz13a5.bodyof r)(rootS3 r) f (fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz13a5.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1b71.

Module Qz1b72.
Import Qz16ba.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a5 Qz16ae Qz1b6f Qz124f Qz1242 Qz16a2 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>checked_activation_calls isW1
(Qz13a5.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
checked_activation_calls isW3
(Qz13a5.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz7e.entry_call caller b2R args(Qz13a5.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz13a5.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz13a5.bodyof b2R)en
[] [] (proj1 Map)scratch_word(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz13a5.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1b72.

Module Qz1b73.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a5 Qz13ab Qz124f Qz1242 Qz16c3 Qz169a Qz1698 Qz16bb Qz1250 Qz436 Qz435 Qz400 Qz3fe Qz3fc Qz3fa Qz7 Qz2f5 Qz7e Qz19d Qz31f Qz1d Qz5 Qz3 Qz17 Qz39b.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition recovery_keccak_length(args:list(exp 64)):bool:=
match nth_error args 1 with
|Some(Const size)=>bool_decide(size=n2w 64)
|_=>false
end.

Local Example signature_keccak_arguments:
forallb(fun r=>checked_activation_arguments isW1 (Qz13a5.bodyof r)(rootS r)
(strlit "keccak256")recovery_keccak_length)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example signature_keccak_keys:
forallb(fun r=>keeps_key(strlit "keccak_st")after_keccak_init(Qz13a5.bodyof r) &&
keeps_key(strlit "keccak_pad")after_keccak_init(Qz13a5.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example observed_keccak_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
forall b entry p s actual bd actual_ls actual_rt ret t,
act isW1(Qz13a5.bodyof r)en b entry p s ->
calls_here p(strlit "keccak256")actual ->
Qz7e.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->
evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t
At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Enter)
as(Map & Rooms & _ & _ & Alloc).
assert(Code:code en=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(act_reached isW1 _ _ _ _ _ _ At)as Path.
pose proof(path_code _ _ Code _ _ Path)as SiteCode.
destruct(closed2_wcall r scratchStart en Batch Code Hd (N.le_refl _) Alloc Rooms
b entry p s(strlit "keccak256") actual At Call eq_refl)as(rs & Need & Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(activation_arguments_sound isW1(Qz13a5.bodyof r)en(rootS r)
(strlit "keccak256")recovery_keccak_length b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as <-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(out & -> & EvalOut & Out).
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(n & _ & EvalLen & Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as <-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(initialized_precompile_heap_and_sponge input ctxt initial k site caller Decls Visit Mark)
as(_ & StatePtr & PadPtr & AlignState & AlignPad & StateRoom & PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState & KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState & ClosedPad).
pose proof(proj2(reached_keeps_key _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(reached_keeps_key _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n sponge_frontier<=scratchStart)by(vm_compute;discriminate).
assert(Fits:hash_permissions frame sponge_state_address sponge_pad_address out).
{ repeat split;intros a Cell [Hit _];specialize(Above a Cell);lia. }
exact(keccak256_preserves_frame (set_locals als(dec_clock s)) t
sponge_state_address sponge_pad_address out 64 ret SiteCode StateAt PadAt Out Len
ltac:(vm_compute;reflexivity) AlignState AlignPad ltac:(lia) ltac:(lia) ltac:(lia)
Return frame Fits Own).
Qed.
End Qz1b73.

Module Qz1b74.
Import Qz16ba.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ab Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1b73 Qz13ac Qz1247 Qz2f4 Qz1a3 Qz944 Qz945 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz39b Qzee1 Qz2b7 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(excluded_entry byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>checked_activation_calls isW1 (Qz13a5.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en (rootS r)
signature_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz13a5.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(excluded_body _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz1b74.

Module Qz1b75.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz19a Qz4d Qz7f Qz2a0 Qz400 Qz4b Qz40a Qz1244 Qz1242 Qz2f5 ProtectedGlobal Qz31b Qz5 Qz3 Qz7e Qz43e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bn_workspace_globals (g:fmap mlstring(panSem.v 64)):Prop:=
exists gamma exponents,
FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\
FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\
gamma<>n2w 0 /\w2n gamma+384<=scratchStart /\w2n exponents+352<=scratchStart.

Definition bn_workspace_rooms {F}(s:state 64 F):Prop:=bn_workspace_globals(globals s).
Definition bn_keys:=[strlit "bn_gamma";strlit "bn_expw"].

Definition bn_workspace_spans:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].

Local Abbreviation bn_initializer:=(function_body guestFn_bn254_init).
Local Definition bn_loaded_guard:exp 64:=
Cmp NotEqual (Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition bn_loaded_check:prog 64:=If bn_loaded_guard (panLang.Return(Const(n2w 0))) panLang.Skip.

Local Definition alloc_product key left right:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition make_gamma:=alloc_product(strlit "bn_gamma")6 64.
Local Definition make_exponents:=alloc_product(strlit "bn_expw")44 8.
Local Definition after_gamma_alloc:prog 64:=
match bn_initializer with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition exponent_scope:=after_stores 12 after_gamma_alloc.
Local Definition after_exponent_alloc:prog 64:=
match exponent_scope with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:
bn_initializer=Seq bn_loaded_check(Seq make_gamma after_gamma_alloc) /\
exponent_scope=Seq make_exponents after_exponent_alloc.
Proof. split;reflexivity. Qed.

Local Lemma gamma_test_value {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->
eval s bn_loaded_guard=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold bn_loaded_guard;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=
Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.

Local Lemma loaded_check_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_loaded_check,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn bn_loaded_check);cbn[bn_loaded_check evaluate_body].
rewrite(gamma_test_value s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test;
[apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.

Theorem initialized_bn254_guard_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(loaded_check_returns s gamma Pointer Nonzero);reflexivity.
Qed.

Local Lemma same_global_allocation {F}(s:state 64 F) key e n:
eval s e=Some(ValWord(n2w n)) ->
evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=
evaluate(allocate_global_bytes key n,s).
Proof.
intro Exact;unfold allocate_global_bytes.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.

Local Lemma prefix_stores_keep_globals {F} n p(s t:state 64 F) ret:
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en,globals en=globals s /\code en=code s /\
evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Tail).
destruct(IH _ _ Tail)as(en & Globals & Code & Rest).
exists en;split;[rewrite Globals;exact(proj2(store_keeps_bindings _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.

Theorem bn254_init_installs_workspaces {F}(s t:state 64 F)hp ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
sourceBase<=w2n hp<=w2n heap_limit ->
evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->
bn_workspace_rooms t.
Proof.
intros Code Zero Heap (Low & High) Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn bn_loaded_check)in Run;cbn[bn_loaded_check evaluate_body]in Run.
rewrite(gamma_test_value s (n2w 0) Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(returning_sequence make_gamma after_gamma_alloc s t ret eq_refl Run)as(u & GAllocate & Gamma).
unfold make_gamma,alloc_product in GAllocate;
rewrite(same_global_allocation s (strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)]) 384 eq_refl)in GAllocate.
destruct(allocate_global_layout s u(strlit "bn_gamma")384 hp Code Heap High
ltac:(vm_compute;reflexivity)GAllocate)as(Grow & NextLimit & _ & GGlobals).
set(next:=heap_next hp(n2w 384))in *.
destruct(prefix_stores_keep_globals 12 after_gamma_alloc u t ret Gamma)as(v & Before & CodeBefore & Exp).
change(evaluate(exponent_scope,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(returning_sequence make_exponents after_exponent_alloc v t ret eq_refl Exp)as(w & EAllocate & End).
unfold make_exponents,alloc_product in EAllocate;
rewrite(same_global_allocation v (strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)]) 352 eq_refl)in EAllocate.
assert(Cv:code v=guest_table).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(allocate_global_layout v w(strlit "bn_expw")352 next Cv NextHeap NextLimit
ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom & ExpLimit & _ & ExpGlobals).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n heap_limit)with scratchStart in *.
split.
+ intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+ exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.

Lemma bn_guarded_child {F}(s:state 64 F)p t:
bn_workspace_rooms s ->child_run bn_initializer s p t ->
local_global_check bn_keys p /\bn_workspace_rooms t.
Proof.
intros Live Step;pose proof Live as(gamma & exponents & G & E & NZ & B & C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(bn_loaded_check,s)=(None,_)|-_=>
rewrite(loaded_check_returns s gamma G NZ)in Run;discriminate Run end.
Qed.
End Qz1b75.

Module Qz1b76.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz2f5 Qz43e Qz2b8 Qz31a Qz7e Qz31f Qz19d Qz5 Qz100d.

Open Scope N_scope.

Section GuardedGlobals.
Context {F : Type} (keys : list mlstring) (valid : fmap mlstring (panSem.v 64) -> Prop).
Hypothesis agrees : forall g h,
(forall k, List.In k keys -> FLOOKUP h k = FLOOKUP g k) -> valid g -> valid h.

Variable guarded : prog 64 -> Prop.
Hypothesis guarded_return : forall p (s : state 64 F),
guarded p -> global_post valid 0 p s.
Hypothesis guarded_child : forall p (s : state 64 F) q u,
guarded p -> valid (globals s) -> child_run p s q u ->
local_global_check keys q /\ valid (globals u).
Hypothesis checked_entry : forall (s : state 64 F) f args body ls rt,
code s=guest_table -> Qz7e.entry_call s f args body ls rt ->
guarded body \/ local_global_check keys body.

Local Definition screened p := guarded p \/ local_global_check keys p.
Local Opaque evaluate guest_table.

Local Lemma checked_local_child p (s : state 64 F) q u :
local_global_check keys p -> lchild p s q u -> local_global_check keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.

Local Lemma checked_child p (s : state 64 F) q u :
code s=guest_table -> local_global_check keys p -> child_run p s q u -> screened q.
Proof.
intros Code Check Step.
destruct(child_cases p s q u Step)as[Local|(f & args & ls & rt & _ & Entry & ->)].
- right;exact(checked_local_child p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.

Local Lemma screened_post (x : prog 64 * state 64 F) :
code (snd x)=guest_table -> screened (fst x) -> global_post valid 0 (fst x) (snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code [Guard|Check];[exact(guarded_return p s Guard)|].
refine(global_step_post keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=guest_table).
{ exact(path_code p s Code q u(reached_child _ _ _ _ _ _ (reached_root p s) Step)). }
exact(IH(q,u)(child_decreases _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.

Theorem guarded_globals_at_sites root (start : state 64 F) :
code start=guest_table -> local_global_check keys root -> valid (globals start) ->
forall p s, reached root start p s -> valid (globals s).
Proof.
intros Code Check First p s Route.
assert(Each : screened p /\ valid(globals s)).
{ induction Route as[|a en b out Route [Safe Live] Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+ destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+ assert(Ce:code en=guest_table)by exact(path_code _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->global_post valid 0 q u).
{ intros q u Edge.
pose proof(path_code _ _ Code _ _ (reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(screened_post(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
* exact(Post _ _ (seq_left_run _ _ _) _ _ H Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (while_body_run _ _ _ _ H H0 H1) _ _ H2
ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _) Live).
* exact(Post _ _ (called_run _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End Qz1b76.

Module Qz1b77.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b75 Qz1b76 Qz43e Qz2f5 Qz943 Qz5 Qz3 Qz7e Qz19d Qz5d6 Qz1698 Qz5eb Qz433 Qz434 Qz72 Qz5f Qz4b Qz17 Qz431 Qz43a Qz4 Qz8c Qz1a2 Qz437 Qz1d Qz22 Qz1a3 Qz1242 Qz1244.

Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation init_body := (function_body guestFn_bn254_init).
Local Definition bn_init_name := strlit "bn254_init".

Local Definition checks_bn p :=
keeps_key (strlit "bn_gamma") (fun _=>true) p &&
keeps_key (strlit "bn_expw") (fun _=>true) p.
Local Definition checks_bn_entry (e:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst e=bn_init_name) || checks_bn(fst(snd(snd e))).
Local Example bn_entries_checked:
forallb checks_bn_entry (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:
FLOOKUP guest_table bn_init_name=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma checks_bn_sound p:checks_bn p=true ->local_global_check bn_keys p.
Proof.
unfold checks_bn,bn_keys;rewrite andb_true_iff;intros[A B] k [<-|[<-|[]]];assumption.
Qed.

Local Lemma bn_entry {F}(s:state 64 F) f args body ls rt:
code s=guest_table -> Qz7e.entry_call s f args body ls rt ->
body=init_body \/local_global_check bn_keys body.
Proof.
intros Code (vs & Args & Lookup & Tick).
destruct(bool_decide(f=bn_init_name))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(mapped_body _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _
(Qz943.guest_table_in _ _ Decl))as Check.
unfold checks_bn_entry in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(checks_bn_sound _ Check).
Qed.

Local Lemma bn_agrees g h:
(forall k,In k bn_keys ->FLOOKUP h k=FLOOKUP g k) ->
bn_workspace_globals g ->bn_workspace_globals h.
Proof.
intros Same(gamma & exponents & G & E & NZ & B & C).
exists gamma,exponents;rewrite (Same(strlit "bn_gamma")),(Same(strlit "bn_expw")) by (cbn[bn_keys In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.

Lemma bn_warm_return {F}(s:state 64 F):
bn_workspace_rooms s ->
evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma & exponents & G & E & NZ & B & C).
exact(initialized_bn254_guard_returns s gamma G NZ).
Qed.

Theorem bn_workspaces_at_sites {F} p (s:state 64 F):
code s=guest_table ->checks_bn p=true ->bn_workspace_rooms s ->
forall q t,reached p s q t ->bn_workspace_rooms t.
Proof.
intros Code Check First.
refine(guarded_globals_at_sites bn_keys bn_workspace_globals bn_agrees
(fun body=>body=init_body) _ _ bn_entry p s Code(checks_bn_sound _ Check)First).
- intros body en -> r out Run _ _ Live.
rewrite(bn_warm_return en Live)in Run;injection Run as <- <-;exact Live.
- intros body en q out -> Live Step;exact(bn_guarded_child en q out Live Step).
Qed.

Local Definition before_bn_init := fst(split_sequence 7 main_body).
Local Definition after_mem_before_bn := fst(split_sequence 6 after_mem_init).
Local Definition bn_call :prog 64:=panLang.Call(Some(None,None))bn_init_name [].
Local Definition bn_runtime := snd(split_sequence 8 main_body).

Local Definition bn_cold_callees f:=fork_startup f && negb(bool_decide(f=bn_init_name)).
Local Example bn_cold_closed:
forallb(Qz2f5.entry_ok(strlit "bn_gamma")bn_cold_callees)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example bn_startup_checked:
init_spine portable_precompile_call fork_startup 8 main_body=true /\
arena_check checkpoint_env after_mem_before_bn=true /\
keeps_key (strlit "bn_gamma") bn_cold_callees before_bn_init=true /\
checks_bn bn_runtime=true /\
declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque before_bn_init after_mem_before_bn bn_runtime.

Local Lemma none_sequence {F} a b (s t:state 64 F):
evaluate(Seq a b,s)=(None,t) ->
exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.

Local Transparent before_bn_init after_mem_before_bn.
Local Lemma returning_startup_bn {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
evaluate(fst(split_sequence 8 main_body),s)=(None,t) ->
bn_workspace_rooms t.
Proof.
intros Map Base Zero Boot.
pose proof(split_sequence_evaluate 7(fst(split_sequence 8 main_body))s)as Split.
change(evaluate(fst(split_sequence 8 main_body),s)=
evaluate(Seq before_bn_init(Seq bn_call panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(none_sequence _ _ _ _ Boot)as(en & Prefix & Rest).
destruct(none_sequence _ _ _ _ Rest)as(done & Init & End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as <-.
pose proof(mapped_preserved _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_ & ArenaCheck & KeepGamma & _ & _).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(run_keeps_key _ _ bn_cold_closed (before_bn_init,s) (proj1 Map) KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:guest_arenas en).
{ change(evaluate(Seq first_initializer after_mem_before_bn,s)=(None,en))in Prefix.
destruct(none_sequence _ _ _ _ Prefix)as(mid & Mem & Tail).
exact(arena_check_sound checkpoint_env checkpoint_env_sound _ ArenaCheck
mid en None (mapped_preserved _ _ _ _ Mem Map)(first_initializer_arenas s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp & fp & sp & (Heap & _ & _) & (Low & High & _)).
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)
as(vs & body & ls & sh & value & out & Args & Lookup & Return & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 At) bn_init_decl Lookup)as ->.
exact(bn254_init_installs_workspaces (set_locals ls(dec_clock en)) out hp value
(proj1 At) Gamma Heap (conj Low High) Return).
Qed.

Local Transparent guest_table bn_runtime.
Theorem initialized_bn_workspaces input ctxt initial k site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
forall p t,reached site caller p t ->bn_workspace_rooms t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz437.declaration_base _ _ _ Decls).
destruct bn_startup_checked as(Spine & _ & _ & Safe & CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(declared_literal_sound (strlit "bn_gamma")(n2w 0)guestAst _ initial false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & Tick);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine portable_precompile_call fork_startup 8 main_body main site caller
(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)
as(ready & Boot & At).
change(reached bn_runtime ready site caller)in At.
pose proof(returning_startup_bn main ready Map Base Zero Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (Map:mapped main))as Ready.
exact(bn_workspaces_at_sites bn_runtime ready (proj1 Ready)Safe Rooms p t
(reached_trans _ _ _ _ _ _ At Tail)).
Qed.

Lemma bn_workspace_okG {F}(s:state 64 F):
bn_workspace_rooms s ->okG scratchStart bn_workspace_spans s.
Proof.
intros(gamma & exponents & G & E & NZ & B & C) key size ptr Member Bind.
cbn[bn_workspace_spans In]in Member;destruct Member as[Eq|[Eq|[]]];
injection Eq as <- <-.
- rewrite G in Bind;injection Bind as <-;exact B.
- rewrite E in Bind;injection Bind as <-;exact C.
Qed.
End Qz1b77.

Module Qz1b78.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b75 Qz1b77 Qz1b70 Qz16c3 Qz1698 Qz1244 Qz1242 Qz13a5 Qz1d Qz7e Qz19d Qz31f Qz5 Qz3 Qz1a3 Qz17 Qz4b Qz162 Qz1247.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Local Example batch5_keeps_statics:
forallb(fun r=>root_keeps(Qz13a5.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch5_layout input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\
(forall y sh args0 tail s,reached(Qz13a5.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart) /\
(forall p s,reached(Qz13a5.bodyof r)en p s ->
bn_workspace_rooms s /\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply reached_trans;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(initialized_bn_workspaces input ctxt initial k site caller Decls Visit Mark p s FromCaller)
as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart (Qz13a5.bodyof r)en (proj1 Map)
(proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++bn_workspace_spans)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.

Theorem initialized_bn_warm_call input ctxt initial k site caller p s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
reached site caller p s ->calls_here p(strlit "bn254_init")args ->
code s=guest_table ->Qz7e.entry_call s(strlit "bn254_init")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(initialized_bn_workspaces input ctxt initial k site caller
Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qz1247.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(function_body guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(bn_warm_return _ Warm)in Run;injection Run as <- <-;reflexivity.
Qed.
End Qz1b78.

Module Qz1b79.
Import Qz16ba.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b70 Qz13a5 Qz16ae Qz124f Qz1242 Qz16a3 Qz1b78 Qz1698 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz17 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>checked_activation_calls isWB
(Qz13a5.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz7e.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz7e.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz7e.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz13a5.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz13a5.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz13a5.bodyof r)en [] [] (proj1 Map)scratch_word(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz13a5.bodyof r)en nSB
pairing_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz1b79.

Module Qz1b7a.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz329 Qz328 Qz5f Qz17 Qz1 Qz5 Qz3 Qz1d0 Qz130 Qzdb Qz2cb.

Open Scope N_scope.
Local Opaque evaluate.

Definition polynomial_room {F}(s:state 64 F) key:Prop:=
exists base,has_word s key base /\polynomial_region base.




Theorem polynomial_submul_keeps_high_cell {F}(s t:state 64 F) dst shift degree ret a:
code s=guest_table ->
has_word s(strlit "a")dst ->has_word s(strlit "s")(n2w shift) ->
has_word s(strlit "db")(n2w degree) ->shift+degree<13 ->
w2n dst+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(bounded_submul_preserves s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold outside_slot;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.

Import Qz1d4 Qz1cf Qz1b Qz3e Qz4d Qz15f Qz464 Qz52 Qz51 Qza4 Qz3c.

Local Ltac array_name := cbn[array_names map In];auto 8.

Theorem rotation_keeps_polynomial_rooms {F}(s t:state 64 F):
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(rotate_after_division,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a & R0 & A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b & R1 & B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x & S0 & X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y & S1 & Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp & Tmp & T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_ & Bound & _);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(euclid_rotation_result s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)
as(R0' & R1' & S0' & S1' & Tmp' & _).
assert(Q':has_word t(strlit "q")q).
{ unfold has_word;rewrite(framed_sound (strlit "q")rotate_after_division eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[array_names map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.

Theorem rotation_keeps_high_cell {F}(s t:state 64 F) tmp a:
code s=guest_table ->has_word s(strlit "tmp")tmp ->
w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(rotate_after_division,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(seq_done _ _ _ _ Run)as(v & Copy & Decl).
destruct(normal_decl _ _ _ _ _ _ Decl)as(j & z & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(seq_done _ _ _ _ Tail)as(u & Loop & Swap).
destruct(Qz15f.copy_call_range s v
(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416
Code Tmp eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)
Copy)as(Locals & Copied).
assert(TmpStart:has_word entry(strlit "tmp")tmp).
{ unfold entry,has_word;cbn [set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(arithmetic_read_only_sound _ (@no_reads_sound F)
polynomial_swap eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->outside_slot tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(update_loop_other entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End Qz1b7a.

Module Qz1b7b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz329 Qz4 Qz1242 Qz124f Qz1 Qz3 Qz5 Qz1247 Qz1b7a Qz2f4 Qz16b3 Qz16b9 Qz123 Qz1250 Qz16b7 Qz7e Qzfcc SiteEm Qzee1 Qz2b8.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_prefix:=fst(split_sequence 9 initialized_body).
Definition inverse_outer_loop :=
match snd(split_sequence 9 initialized_body)with Seq p _=>p|_=>panLang.Skip end.
Definition inverse_post :=
match snd(split_sequence 9 initialized_body)with Seq _ p=>p|_=>panLang.Skip end.

Lemma inverse_split_at_allocations {F}(s:state 64 F):
evaluate(initialized_body,s)=
evaluate(Seq inverse_prefix(Seq inverse_outer_loop inverse_post),s).
Proof. exact(split_sequence_evaluate 9 initialized_body s). Qed.

Local Definition inverse_ranges:renv:=(strlit "d",384)::map(fun x=>(x,416))array_names.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition phase_wreq f args :=
if arithmetic_function 20 f then Some [] else wreq1 f args.
Local Definition phase_known f:bool:=arithmetic_function 20 f ||
memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition not_allocator f:=negb(bool_decide(f=strlit "alloc")).
Local Definition no_active_store p:bool:=
match p with Store dst _=>match ev_offset dst with Some _=>false|None=>true end|_=>true end.

Local Definition phase_check p:bool:=
chk summarized phase_wreq no_span ordinary [] [] inverse_ranges [] p &&
forallb phase_known(Qz1247.callees p) &&
forallb not_allocator(Qz1247.callees p) &&
forallb(fun q=>handler_resumes q && no_active_store q)(Qz1247.subs p) &&
checked_writes p.
Local Example inverse_prefix_checked:phase_check inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:phase_check inverse_post=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz100d Qz101c Qz31f Qz19d Qz16b4 Qz2b7 Qz51.

Local Opaque guest_table inverse_prefix inverse_post.

Local Lemma phase_ranges {F}(s:state 64 F) out:
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
okH scratchStart inverse_ranges s.
Proof.
intros Rooms D Output key size ptr [Item|Item] Read.
- injection Item as <- <-;unfold has_word in D;rewrite D in Read;injection Read as <-;exact Output.
- apply in_map_iff in Item as(name & Eq & Member).
injection Eq as <- <-.
destruct(Rooms name Member)as(base & Has & _ & Fits & _).
unfold has_word in Has;rewrite Has in Read;injection Read as <-;exact Fits.
Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Lemma checked_inverse_phase_keeps_cell {F} root(start:state 64 F) a:
code start=guest_table ->phase_check root=true ->
okH scratchStart inverse_ranges start ->scratchStart<=w2n a ->
cell_post a root start.
Proof.
intros Code Check Input Above.
unfold phase_check in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body & Calls) & NoAlloc) & Sites) & Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
assert(Alloc:forall y sh args tail s,
lreach root start(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(calls_callees root (DecCall y sh(strlit "alloc")args tail)
(strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart [] s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok [] start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->
exists se env ix,chk summarized phase_wreq no_span ordinary [] se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(chk_sound summarized phase_wreq no_span ordinary [] scratchStart root start
Code Hd (N.le_refl _)Alloc Globals [] inverse_ranges [] p s
Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,
lreach root start(fst x)(snd x) ->cell_post a(fst x)(snd x)).
{ induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=guest_table)by exact(lreach_code root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers & Ordinary).
destruct(ReachedCheck p s At)as(se & env & ix & Valid & Room & Indices & Shapes).
refine(resumable_memory_step a p s
(reached_checked _ _ _ _ Code Writes(lreach_reached _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+ intros dst v Address Value.
cbn[no_active_store]in Ordinary;destruct(ev_offset e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply misses_below.
exact(N.le_trans _ _ _
(store_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(byte_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(child_decreases _ _ _ _(lchild_child _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(calls_callees _ _ _ _ Member Here))as Known.
unfold phase_known in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+ intros r t Eval _.
destruct Entry as(vs & Args & Lookup & Tick);rewrite Cs in Lookup.
pose proof(@arithmetic_functions_sound F 20 f Arithmetic vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+ change(memb f (map strlit ["memzero";"memcpy";"heap_release"])=true)in Known;apply memb_in in Known.
destruct(wcall_site summarized phase_wreq no_span ordinary [] scratchStart env ix f args s
Hd(callok_of summarized phase_wreq no_span ordinary [] se env ix p f args Valid Here)
eq_refl Room Indices(Globals _ _ At))as(rs & Need & Fits).
unfold phase_wreq in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* intros r t Eval _.
exact(heap_helper_keeps_cell s t (strlit "heap_release") args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.

Theorem inverse_fixed_phase_keeps_cell {F} p(s:state 64 F) out a:
p=inverse_prefix \/p=inverse_post ->
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
scratchStart<=w2n a ->
cell_post a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:phase_check p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(checked_inverse_phase_keeps_cell p s a Code Check (phase_ranges s out Rooms D Out)Above).
Qed.
End Qz1b7b.

Module Qz1b7c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters SourceSemantics.
Import Qz13d Qz14a Qz13c Qz3c Qz1b Qze2 Qz102 Qz138 Qz123 Qz52 Qz51 Qz122 Qz4d Qz1 Qz3 Qz5 Qz2cb Qz133 Qz1b7a Qz329 Qz328 Qz17 Qz3e Qz3d Qz13b Qz139 Qz130 Qz131 Qz64 Qz1d3.
Import extra.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma resuming_local_binding {F} name sh f es p(s t:state 64 F) r:
resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->
exists vs b ls rt val z u,
extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\
t=leave_local s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];
try solve[intros [= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros [= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.

Local Lemma quad_number v : shape_of v=quad_shape -> exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=quad_shape)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.

Local Lemma quotient_store_keeps_high {F}(s t:state 64 F) q d n cf x a:
has_word s(strlit "q")q ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
w2n q+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Store quotient_address(Var Local(strlit "cf")),s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Q D Nn Bound V (w0 & w1 & w2 & w3 & -> & Num) Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=
Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(store_coefficient_effect s t quotient_address(Var Local(strlit "cf"))
q (32*(d-n)) w0 w1 w2 w3 At V StoreRun a).
assert(Apart:outside_slot q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite <-N.add_assoc.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.

Local Lemma assigned_division_index {F}(s t:state 64 F) base:
code s=guest_table ->has_word s(strlit "r0")base ->accessible_coefficients s base ->
evaluate(degree_call(strlit "r0"),s)=(None,t) ->
exists fuel,division_index t base fuel.
Proof.
intros Code Base Access Run.
destruct(assigned_degree s t _ base Code Base Access Run)as(v & Locals & Mem & Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> & _)|(d & D & -> & _ & Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold zero_suffix,coefficient_cell in *;rewrite Mem;exact Above.
Qed.

Theorem division_iteration_keeps_high {F}(s t:state 64 F) dst src qb d n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
polynomial_region dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(division_iteration,s)=(None,t) ->
memory t a=memory s a /\exists fuel,division_index t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(normal_decl _ _ _ _ _ _ Run)as(top & lead & _ & Bind & ->).
set(st:=set_var(strlit "top")top s)in *.
destruct(resuming_local_binding _ _ _ _ _ _ _ None Logic.I Bind)
as(vs & body & ls & rt & cf & z & finish & Args & Lookup & Mul & Shape & Tail & ->).
destruct(quad_number cf Shape)as(x & Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst ((proj1(@fq_arithmetic_frames F)) _ _ _ _ Lookup
(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(seq_done _ _ _ _ Tail)as(mid & StoreRun & Rest).
assert(Locals:has_word sc(strlit "q")qb /\has_word sc(strlit "d0")(n2w d) /\
has_word sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc & Dc & Nc & Cf).
pose proof(quotient_store_keeps_high sc mid qb d n cf x a Qc Dc Nc Degree Cf Number
Qroom Above StoreRun)as StoreMemory.
destruct(Qz4d.store_keeps_bindings _ _ _ _ StoreRun)as(Lm & _).
assert(Cm:code mid=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:has_word mid(strlit "r0")dst /\has_word mid(strlit "r1")src /\
has_word mid(strlit "d0")(n2w d) /\has_word mid(strlit "d1")(n2w n) /\
local_number mid(strlit "cf")x).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0 & M1 & Md & Mn & Mx).
destruct(seq_done _ _ _ _ Rest)as(u & Reduce & Scan).
destruct(submul_call_entry mid u dst src d n x Cm M0 M1 Md Mn (proj1 Degree)Mx Reduce)
as(en & last & ret & SubArgs & Db & EnMem & Sub & UMem & UL).
destruct SubArgs as(EnCode & EnDst & _ & Sh & _).
pose proof(polynomial_submul_keeps_high_cell en last dst(d-n)n ret a EnCode EnDst Sh Db
ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:has_word u(strlit "r0")dst)by(unfold has_word;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(mapped_preserved _ _ _ _ Reduce(mapped_preserved _ _ _ _ StoreRun
(mapped_preserved _ _ _ _ Mul Map))). }
pose proof(polynomial_region_access u dst Um Room)as Access.
destruct(assigned_division_index u finish dst(proj1 Um)U0 Access Scan)as(fuel & Index).
destruct(assigned_degree u finish _ dst(proj1 Um)U0 Access Scan)as(_ & _ & Scanned & _).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree & Cap & Rank & Word & TailZero)].
+ left;destruct Neg as(-> & Word);split;[reflexivity|].
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
+ right;exists degree;repeat split;try assumption.
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
Qed.

Import Qzfcc.

Lemma returning_while_frame {F} g body P (s t:state 64 F) a:
(forall (u v:state 64 F) flag r,
P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(body,dec_clock u)=(r,v) ->
resumes r ->P v /\memory v a=memory u a) ->
P s ->evaluate(While g body,s)=(None,t) ->
P t /\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as <-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as <-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next & Mem).
all:rewrite <-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.

Lemma division_keeps_polynomial_rooms {F}(s t:state 64 F):
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base & Bound & Span).
assert(Check:framed key (While division_guard division_iteration)=true).
{ cbn[array_names map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
reflexivity. }
exists base;split;[|exact Span].
unfold has_word in *;rewrite(framed_sound key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.


Definition division_counter {F}(s:state 64 F):Prop:=
has_word s(strlit "d0")(n2w 0-n2w 1)%w \/
exists d,d<13 /\has_word s(strlit "d0")(n2w d).

Local Lemma division_counter_taken {F}(s:state 64 F)n flag:
n<13 ->division_counter s ->has_word s(strlit "d1")(n2w n) ->
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->
exists d,n<=d<13 /\has_word s(strlit "d0")(n2w d).
Proof.
intros N [Neg|(d & D & Word)] Nn Guard Nonzero.
- rewrite(sentinel_guard s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(small_signed_guard s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.

Local Lemma division_index_counter {F}(s:state 64 F) dst fuel:
division_index s dst fuel ->division_counter s.
Proof. intros[(_ & Word)|(d & D & _ & Word & _)];[left;exact Word|right;exists d;auto]. Qed.

Theorem division_loop_keeps_high {F}(s t:state 64 F) dst src qb n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->polynomial_region dst ->
w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u /\has_word u(strlit "r0")dst /\
has_word u(strlit "r1")src /\has_word u(strlit "q")qb /\
has_word u(strlit "d1")(n2w n) /\division_counter u).
refine(proj2(returning_while_frame _ _ P s t a _ (conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r (M & Dr & Sr & Qr & Nr & I) G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;
exact(False_rect _(falls_through_sound division_iteration eq_refl (dec_clock u) v _ Body)). }
subst r.
destruct(division_counter_taken u n flag N I Nr G Active)as(d & Degree & D).
destruct(division_iteration_keeps_high(dec_clock u)v dst src qb d n a
M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem & (fuel & New)).
refine(conj (conj(mapped_preserved _ _ _ _ Body M)_) Mem).
unfold has_word in *;repeat split;try exact(division_index_counter v dst fuel New);
match goal with |-FLOOKUP _ ?key=_=>
rewrite(framed_sound key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End Qz1b7c.

Module Qz1b7d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz32d Qz301 Qz1d6 Qz2fa Qz32b Qz32c Qz1d4 Qz1b7c Qz1b7a Qz1b7b Qz329 Qz328 Qz13d Qz29a Qz3e Qz1 Qz5 Qz3 Qz17 Qz13c Qz3c Qz1b Qze4 Qze2 Qz123 Qz601 Qz51 Qz52 Qz2b7 Qz4d Qz13b Qz8c.
Import extra.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_locals {F}(s:state 64 F) out:Prop:=
has_word s(strlit "d")out /\forall key,In key array_names ->polynomial_room s key.
Local Definition inverse_key key:=key=strlit "d" \/In key array_names.

Local Ltac array_name:=cbn[array_names map In];auto 8.
Local Definition inverse_keyb key:bool:=
existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::array_names).
Local Lemma inverse_key_absent key:inverse_keyb key=false ->~inverse_key key.
Proof.
intros Absent Member.
assert(Yes:inverse_keyb key=true).
{ unfold inverse_keyb;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply inverse_key_absent;vm_compute;reflexivity.

Local Lemma inverse_locals_same {F}(s t:state 64 F) out:
inverse_locals s out ->
(forall key,inverse_key key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
inverse_locals t out.
Proof.
intros(D & Rooms) Same;split.
- unfold has_word in *;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base & Word & Room).
exists base;split;[|exact Room];unfold has_word in *;rewrite Same by(right;exact Member);exact Word.
Qed.

Local Lemma inverse_locals_bind {F}(s u:state 64 F) out key value:
~inverse_key key ->inverse_locals s out ->
inverse_locals(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(inverse_locals_same s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Lemma inverse_locals_leave {F}(s t:state 64 F) out key:
~inverse_key key ->inverse_locals t out ->inverse_locals(leave_local s t key)out.
Proof.
intros Temp Slots;apply(inverse_locals_same t _ out Slots);intros k K.
cbn[leave_local set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Example degree_decl:
FLOOKUP guest_table(strlit "fq_poly_deg")=
Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma polynomial_degree_bind {F} key src tail(s t:state 64 F) base r:
mapped s ->has_word s src base ->polynomial_region base ->resumes r ->
evaluate(degree_bind key src tail,s)=(r,t) ->
exists v en finish,known_degree s base v /\memory en=memory s /\mapped en /\
locals en=locals s |+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=leave_local s finish key /\
(forall out,~inverse_key key ->inverse_locals s out ->inverse_locals en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(resuming_local_binding _ _ _ _ _ _ _ r Flow Run)
as(vs & body & ls & rt & val & z & finish & Args & Lookup & Read & _ & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(polynomial_region_access s base Map Room)as Access.
pose proof(fq_degree_exact callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2)
(function_body guestFn_fq_poly_deg) eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(mapped_preserved _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(inverse_locals_bind s z out key val Temp Locals).
Qed.

Local Lemma degree_guard_unchanged {F}(s t:state 64 F)r:
evaluate(degree_guard,s)=(r,t) ->r=None /\t=s \/r=Some panSem.Break /\t=s \/~resumes r.
Proof.
unfold degree_guard;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];
intros[= <- <-];auto.
Qed.

Local Lemma clear_quotient_keeps_high {F}(s t:state 64 F)q a:
code s=guest_table ->has_word s(strlit "q")q ->polynomial_region q ->
scratchStart<=w2n a ->evaluate(clear_quotient,s)=(None,t) ->
locals t=locals s /\memory t a=memory s a.
Proof.
intros Code Q (_ & Room & Align) Above Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(vs & body & ls & rt & val & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s z 416 q body ls rt val ltac:(vm_compute;reflexivity)
eq_refl Code Look Align ltac:(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia) Body)as(_ & Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.

Local Lemma reduction_and_rotation_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(reduce_then_rotate,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(seq_done _ _ _ _ Run)as(u & Div & Rot).
destruct Slots as(D & Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst & R0 & Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src & R1 & Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
pose proof(division_loop_keeps_high s u dst src q n a Map R0 R1 Q D1 Cap Index Dst
(proj1(proj2 Qroom))Above Div)as Division.
pose proof(division_keeps_polynomial_rooms s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp & Tmp & TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(rotation_keeps_high_cell u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _ (rotation_keeps_polynomial_rooms u t Cu U Rot))(eq_trans Rotation Division)).
unfold has_word in *.
rewrite(framed_sound (strlit "d") rotate_after_division eq_refl _ _ _ Rot Logic.I).
rewrite(framed_sound (strlit "d") (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I).
exact D.
Qed.

Local Lemma inverse_lead_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(read_lead,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(lead & v & _ & Bind & ->).
set(with_lead:=set_var(strlit "lead")lead s)in *.
destruct(normal_bind _ _ _ _ _ _ _ Bind)
as(vs & body & ls & rt & inv & z & finish & _ & Lookup & Read & Tail & ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=
Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9)
(function_body guestFn_fq_inv) inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(MapE:mapped en)by exact(mapped_preserved _ _ _ _ Read Map).
assert(SlotsE:inverse_locals en out).
{ refine(inverse_locals_bind with_lead z out (strlit "linv") inv _ _).
- missing_inverse_key.
- exact(inverse_locals_bind s s out (strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:has_word en(strlit "d1")(n2w n)).
{ unfold en,with_lead,has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:division_counter en).
{ unfold division_counter,has_word in *;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(reduction_and_rotation_frame en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)
as(Final & Rotate).
split.
- apply inverse_locals_leave;[missing_inverse_key|].
apply inverse_locals_leave;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Local Lemma dividend_scan_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->scratchStart<=w2n a ->evaluate(dividend_scan,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst & Dst & Room).
destruct(polynomial_degree_bind _ _ _ s t dst None Map Dst Room Logic.I Run)
as(v & en & final & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(seq_done _ _ _ _ Tail)as(u & Clear & Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q & Q & Qroom).
destruct(clear_quotient_keeps_high en u q a (proj1 MapE)Q Qroom Above Clear)as(Lu & Low).
assert(Counter:division_counter u).
{ unfold division_counter,has_word;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> & _)|(d & D & -> & _)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:has_word u(strlit "d1")(n2w n)).
{ unfold has_word in *;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:inverse_locals u out).
{ apply(inverse_locals_same en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(inverse_lead_frame u final out n a
(mapped_preserved _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done & Rest).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.

Theorem euclid_pass_preserves_layout {F}(s t:state 64 F)r out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_pass,s)=(r,t) ->resumes r ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base & Ptr & Room).
rewrite pass_scan_shape in Run.
destruct(polynomial_degree_bind _ _ _ s t base r Map Ptr Room Flow Run)
as(v & en & finish & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:inverse_locals finish out /\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(degree_guard,en))as[guard u]eqn:Guard.
destruct(degree_guard_unchanged en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(closed_break_sound dividend_scan eq_refl _ _ Tail)).
- exact(False_rect _(pass_cont_free _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> & _)|(n & Cap & -> & _)].
+ exact(False_rect _(guard_rejects_empty en en Word Guard)).
+ exact(dividend_scan_frame en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as <- <-;auto.
- destruct guard;[injection Tail as <- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final & Kept).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.

Theorem euclid_outer_preserves_layout {F}(s t:state 64 F)out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_outer,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall (u v:state 64 F) flag r,mapped u /\inverse_locals u out ->
eval u euclid_guard=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(euclid_pass,dec_clock u)=(r,v) ->resumes r ->
(mapped v /\inverse_locals v out) /\memory v a=memory u a).
{ intros u v flag r (M & Slots) _ _ Body Flow.
destruct(euclid_pass_preserves_layout(dec_clock u)v r out a M Slots Above Body Flow)as(Next & Mem).
exact(conj(conj(mapped_preserved _ _ _ _ Body M)Next)Mem). }
destruct(returning_while_frame euclid_guard euclid_pass
(fun u=>mapped u /\inverse_locals u out) s t a Step (conj Map Locals)Run)
as((_ & Slots) & Keep);exact(conj Slots Keep).
Qed.
End Qz1b7d.

Module Qz1b7e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz329 Qz328 Qz1b7a Qz1ad Qz319 Qz4b Qz2f9 Qz17 Qz1 Qz5 Qz3 Qz3c.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma return_scoped_binding {F} key sh f args tail(s t:state 64 F)ret:
evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->
exists vs body ls rt v z finish,
extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(body,(ls,rt)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\
t=leave_local s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.

Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=
Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Definition array_cursor {F}(s:state 64 F)hp i:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(array_base hp i)) /\
valid_heap_mark(array_base hp i) /\w2n(array_base hp i)=w2n hp+416*i.

Local Lemma array_alloc_next {F}(s t:state 64 F)hp i body ls rt val key:
array_cursor s hp i ->
lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let en:=set_var key val(set_locals(locals s)t)in
val=ValWord(array_base hp i) /\array_cursor en hp(i+1) /\memory en=memory s.
Proof.
intros(Map & Ptr & (Low & High & Align) & Offset) Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s))t (n2w 416)val Code Arg Run)
as(old & Old & Room & Fit & Value & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as <-.
pose proof(next_polynomial_heap(array_base hp i)Align High)as Next.
change(w2n(heap_next(array_base hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:heap_next(array_base hp i)(n2w 416)=array_base hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,array_base_value;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(array_base hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+ split;[rewrite <-Add,Next;lia|split;[rewrite <-Add;exact Fit|]].
rewrite <-Add;unfold heap_next;apply aligned_align.
+ rewrite <-Add,Next,Offset;lia.
Qed.

Local Lemma allocated_tail {F} names tail hp i(s t:state 64 F)ret:
array_cursor s hp i ->evaluate(alloc_prefix names tail,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,array_cursor en hp(i+N.of_nat(length names)) /\
locals en=bind_arrays hp i names(locals s) /\memory en=memory s /\
evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & val & z & last & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
destruct(array_alloc_next s z hp i body ls rt val key Entry Lookup Alloc)
as(-> & New & Same).
destruct(IH _ _ _ New Tail)as(en & finish & Cursor & Locals & Before & End & After).
exists en,finish;split.
+ change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+ exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.

Theorem returning_inverse_allocated_tail {F}(s t:state 64 F)ret out:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,
mapped en /\(forall key,In key array_names ->polynomial_room en key) /\
has_word en(strlit "d")out /\memory en=memory s /\
evaluate(initialized_body,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp & Ptr & Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & mark & z & last & Args & Lookup & Mark & Tail & ->).
injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 Map),heap_mark_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold function_body in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Entry:array_cursor start hp 0).
{ unfold array_cursor,array_base;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(allocated_tail array_names initialized_body hp 0 start last ret Entry Tail)
as(en & finish & (MapE & _ & (_ & Upper & _) & Offset) & Locals & Before & End & After).
assert(Space:inverse_space hp).
{ destruct Bounds as(Low & _ & Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _ (conj _ (conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx & Item).
exists(array_base hp(N.of_nat idx));split.
+ exact(six_bindings en hp _ Locals key idx Item).
+ assert(I:(idx<length array_names)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(inverse_region hp(N.of_nat idx)Space ltac:(lia)).
- unfold has_word in *;rewrite Locals.
unfold start;cbn[array_names map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End Qz1b7e.

Module Qz1b7f.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ff.
Import Qz329 Qz1b7a Qz1b7b Qz1b7d Qz2fa Qz1b7e Qz319 Qz17 Qz43d Qz43b Qz1d Qz437 Qz22 Qz31f Qz19d Qz1a3 Qz1242 Qz3e Qz1 Qz5 Qz3 Qz93e Qz8c Qz944 Qz945 Qz16b3 Qz1250 Qz7e.

Open Scope N_scope.
Local Opaque evaluate.

Local Example outer_is_euclid:inverse_outer_loop=euclid_outer.
Proof. reflexivity. Qed.

Local Example inverse_prefix_preserves_slots:
forallb(fun k=>framed k inverse_prefix)(strlit "d"::array_names)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_prefix_no_ret:no_return inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_outer_no_ret:no_return euclid_outer=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_quiet:evm_quiet_fn(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_decl:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma inverse_initial_code input ctxt initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=guest_table.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.

Local Opaque guest_table inverse_prefix inverse_post euclid_outer.

Local Lemma inverse_prefix_preserves_key {F}(s t:state 64 F) key:
In key(strlit "d"::array_names) ->evaluate(inverse_prefix,s)=(None,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(framed_sound key inverse_prefix
(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member) _ _ _ Run Logic.I).
Qed.

Theorem returning_pairing_inverse_frame {F}(s t:state 64 F) ret out a:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
w2n out+384<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(returning_inverse_allocated_tail s t ret out Map Arena D Run)
as(en & last & MapE & Rooms & Dx & Before & Tail & Mem).
rewrite inverse_split_at_allocations,outer_is_euclid in Tail.
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(inverse_prefix,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)
as(mid & Prefix & LoopPost).
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(euclid_outer,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)
as(after & Loop & Post).
assert(Slots:inverse_locals mid out).
{ split.
- unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid(strlit "d")
(or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base & Bound & Span).
exists base;split;[|exact Span].
unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(mapped_preserved _ _ _ _ Prefix MapE).
destruct(euclid_outer_preserves_layout mid after out a MapM Slots Above Loop)as((Da & Ra) & Kept).
assert(MapA:mapped after)by exact(mapped_preserved _ _ _ _ Loop MapM).
pose proof(inverse_fixed_phase_keeps_cell inverse_prefix en out a (or_introl eq_refl)
(proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(inverse_fixed_phase_keeps_cell inverse_post after out a (or_intror eq_refl)
(proj1 MapA)Ra Da Dest Above (Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.

Theorem pairing_inverse_invocation_frame {F}(s:state 64 F) args body ls rt a:
mapped s ->heap_in_range s ->scratchStart<=w2n a ->
Qz7e.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Map Arena Above Entry (dst & src & addr & -> & Addr & Fit) r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(quiet_call_finishes_as_return s t (strlit "fq12_inv") _ body ls rt r
Code inverse_quiet Entry Run Flow)as(ret & ->).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & -> & Actual & Dest).
rewrite Addr in Actual;injection Actual as <-.
exact(returning_pairing_inverse_frame (set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.

Local Example inverse_heap_mark:
Qz43b.heap_observer(function_body guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.

Theorem initialized_inverse_invocation_frame input ctxt initial k p s args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)p s ->
calls_here p(strlit "fq12_inv")args ->scratchStart<=w2n a ->
code s=guest_table ->Qz7e.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(inverse_initial_code input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
pose proof(Qz437.declaration_base _ _ _ Decls)as Base.
assert(Body:body=function_body guestFn_fq12_inv).
{ destruct(Dest)as(dst & src & addr & -> & _ & _).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & Exact & _).
exact Exact. }
subst body.
assert(Entered:reached Qz1d.entry_call start(function_body guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(source_observer_heap start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(pairing_inverse_invocation_frame s args _ ls rt a(path_mapped _ _ _ _ Map Visit)
Cursor Above Entry Dest).
Qed.
End Qz1b7f.
