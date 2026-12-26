From Candidate Require Import ProofBatch0053 ProofBatch0073 ProofBatch0072 ProofBatch0054 ProofBatch0057 ProofBatch0000 ProofBatch0039 ProofBatch0046 ProofBatch0011 ProofBatch0003 ProofBatch0002 ProofBatch0014 ProofBatch0036 ProofBatch0022 ProofBatch0006 ProofBatch0007 ProofBatch0026 ProofBatch0034 ProofBatch0076 ProofBatch0021 ProofBatch0070 ProofBatch0019 ProofBatch0055 ProofBatch0040 ProofBatch0028 ProofBatch0023 ProofBatch0051 ProofBatch0071 ProofBatch0012 ProofBatch0018 ProofBatch0004 ProofBatch0035 ProofBatch0013 ProofBatch0043 ProofBatch0056 ProofBatch0063 ProofBatch0038 ProofBatch0033 ProofBatch0042 ProofBatch0032 ProofBatch0029 ProofBatch0059 ProofBatch0024 ProofBatch0008 ProofBatch0058 ProofBatch0010 ProofBatch0045 ProofBatch0005 ProofBatch0031 ProofBatch0044 ProofBatch0068 ProofBatch0009 ProofBatch0020 ProofBatch0001 ProofBatch0025 ProofBatch0048 ProofBatch0030 ProofBatch0052 ProofBatch0069 ProofBatch0047 ProofBatch0061 ProofBatch0067 ProofBatch0049 ProofBatch0037 ProofBatch0050 ProofBatch0027 ProofBatch0041 ProofBatch0066 ProofBatch0064 ProofBatch0060 ProofBatch0062 ProofBatch0077 ProofBatch0079 ProofBatch0074 ProofBatch0078 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1a80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qzd6b Qz1715 Qz1714 Qz1713 Qz1718 Qz16f4 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.


(* Give the updater ownership obligations for all segments of the inner
   storage tables, including their arrays after relocation. *)
Lemma own_inner_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_tables_owning s bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
Proof.
intros(hp & old & fresh & warm & Lay) Ext.
destruct(Ext hp old fresh warm Lay)as(G & Ne).
destruct Lay as(H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q & Q & Seg)] Sr;[exact(proj2(proj1 Gr r I) _ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q))
(fun E=>Ne q r Q I(eq_sym E)) _ _ _ _ Seg Sr).
- intros b len[Own|(r & I & Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base & _ & Str & Rep).
exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg).
Qed.

(* The updater may change any of its own arrays. Match by row bindings
   in the new state, without requiring the lookup layout to be unchanged. *)
Lemma restore_inner_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b len a,List.In r L ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h & prev & fresh0 & warm0 & Init) Ext H Pt Grow Dom Byte Keep
(hq & o2 & f2 & w2 & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _)
ht old fresh warm Lay.
pose proof(heap_fold s hp h H(proj1 Init))as Eq;subst h.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
pose proof(heap_fold t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(rows_unique t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(rows_unique t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(rows_unique t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(group_sub s hp _ _ L (fun x I=>in_or_app _ _ _(or_introl I)) G0)as Sub.
pose proof(runtime_group_data_frame s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->apart_from(instance_segments r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J) b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+ intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+ intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
* exact(proj2 G r q I J Ne).
* intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold segment_apart in *;lia.
* exact(Cross q r J I).
* exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J (table_address r) 88 (table_address q) 88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold segment_apart in Dis;rewrite E in Dis;lia.
Qed.
End Qz1a80.

Module Qz1a81.
(* Definitions only. Low-level imports, so that the module defining payment_seed can import this one. *)
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz7e Qz50 Qz1 Qzf Qz1c6 Qz1c5 Qz4be Qz2d4 Qzdb Qze5 Qzd62 Qzd8a Qz34d Qz44f Qzf47 Qzf4d Qzf0a Qzf4e Qz189c Qz18f8 Qz1733 Qz2a3 Qzf43.

Open Scope N_scope.

(* Everything one replay needs, at a single state. *)
Definition live_replay_data {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,
caller_table_links s /\creation_journal_bounds bs tx log bo arr floor /\
rollback_live s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first /\
frame_record child /\child_message_links s child msg.
(* A replay is needed at this head: the epilogue restores, or the child failed and a creation finish may restore again. *)
Definition replay_head {F}(s:state 64 F)child:=~unchanged_epilogue_entry s \/gas_cell s child 160<>panSem.Word(n2w 0).

(* What the consumers use of one creation finish: the child's rows, the words from the continuation record up outside the
   child's own record, and the child's credit. *)
Definition creation_kept {F}(ready mid:state 64 F)(rec child:word 64):Prop:=
nested_child_rows mid child /\
(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\
spendable mid child<=spendable ready child.
Definition clean_creation_effects {F}(start:state 64 F)(cut:N):Prop:=
forall fin ready mid child rec,reached Qz1d.entry_call start Qz34d.finish_body fin ->active_child fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz34d.finish_body fin creation_finish_prefix ready ->state_frame ready=state_frame fin ->
has_word ready(strlit "child")child ->has_word ready(strlit "kind")(n2w 2) ->gas_cell ready child 160=panSem.Word(n2w 0) ->
nested_child_rows ready child ->evaluate(creation_finish_prefix,ready)=(None,mid) ->cut<=clock mid ->creation_kept ready mid rec child.

(* The weakest form the consumers use. Clause 2 speaks about one state, the finishing driver head. Clause 3 is the effect of
   one finish of a creation child that did not fail. *)
Definition rollback_heads_from {F}(start:state 64 F)(cut:N):Prop:=
(forall head pre child,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->active_child(dec_clock pre)child ->nested_child_rows(dec_clock pre)child) /\
(forall head pre site fin child,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->state_frame fin=state_frame site ->
reached Qz1d.entry_call start Qz34d.finish_body fin ->active_child(dec_clock pre)child ->
replay_head(dec_clock pre)child ->live_replay_data(dec_clock pre)child) /\
clean_creation_effects start cut.
End Qz1a81.

Module Qz1a82.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz9f7 Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qz183 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b.

Import Qz1623 Qz1624.
Import Qz1641.
Import Qz1646 Qz1644.
Import Qz1620.
Import Qz1625 Qz1621.
Import Qz1626 Qz1640.
Import Qz1a3 Qz1622 Qz843 Qze5 Qz1639 Qzefc Qzf4b Qzf0b Qz1c8 Qz163a Qz1643.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1724.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1729 Qz1727 Qz1725 Qz172f Qz1733 Qz1735 Qz1734 Qz1626 Qz1622 Qz1639 Qz1640 Qz15e6 Qz67b Qzdd7 Qz46 Qz455.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qzd6b Qz18a0 Qzd62 Qz3 Qz18f8 Qz1735 Qz1733 Qz1920 Qzd57 Qz465 Qz260 Qz17 Qz1a7c Qz5 Qz6b0 Qz189c.
Import Qz1a6b Qz1a59 Qz1924 Qz50 Qz162 Qz1684.
Import Qzdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import Qzd6b Qz1924 Qz1a7d Qz1a6b Qzf0a Qz1733 Qz191e Qz46 Qze5 Qzefa Qz843 Qz67b Qz162 Qz4b.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qzd6b Qz1715 Qz1714 Qz1713 Qz1718 Qz16f4 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz162.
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
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzd76.
Import Qzd6b Qzd68.
Import Qzd77.
Import Qz154 Qzd78 Qzdec Qzdeb Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Import Qze49 Qze1e Qze48 Qz161 Qze15 Qze1d.
Import Qze5 Qzefa Qzefc Qzefe Qz843.
Import Qz1643 Qzf0b Qz1614 Qz1639 Qz15e6 Qz1642 Qz6b0.
Import Qz1622 Qz1640 Qz1626 Qz15f4.
Import Qz1623 Qz17af Qz260 Qzd57 Qz163a Qz161e Qz1612.
Import Qz17b6 Qz1a7e Qz1a7f Qz1a80 Qz1a70 Qz11fa Qz18a0 Qzf0a Qzf4e.
Import Qz1a81.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem live_replay_iteration_rows {F}(u v:state 64 F)tx floor log buf address prior count (initial:word 64) child warm_floor a b:
mapped u ->w2n tx+72<=w2n address ->w2n initial<=journal_capacity ->heap_ptr_at u warm_floor ->frame_record child ->
FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->
full_journal_directory u tx floor log buf address prior(w2n count) ->
journal_targets u log(w2n initial)(known_journal_table u tx address prior) ->child_access_rows u warm_floor child a b ->
(forall en hp outer rows,state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)u) ->
transaction_storage_directory u tx hp log buf outer rows ->table_address outer=address ->
(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) ->
exists bs msg fence first owns,runtime_tables_owning en bs tx msg fence first owns /\
(forall r,List.In r rows ->forall c n,instance_segments r c n ->owns c n) /\
load_table(memory en)child 168=load_table(memory en)msg 152 /\load_table(memory en)child 176=load_table(memory en)msg 160) ->
evaluate(journal_body,u)=(None,v) ->child_access_rows v warm_floor child a b /\(forall x,w2n heap_limit<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range (hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner) Hist Warm Sites Run.
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & L & _) & _).
assert(At0:warm_floor=hp)by(unfold heap_ptr_at in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(row_segments_below u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite <-Id in Ord;lia).
destruct(restore_physical_table_update u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en & fin & out & T & K & Before & After & Branch).
pose proof(journal_targets_prefix u u log (w2n count)(w2n initial) _ Hist ltac:(lia) Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab & key & val & Tab0 & Key0 & Val0 & Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(decrement_keeps_directory u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:preserves_rollback_records u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:child_access_rows en warm_floor child a b)by exact(rollback_rows_same_heap u en warm_floor child a b(f_equal (@memory _ _)Before)(f_equal (@memaddrs _ _)Before)(f_equal (@be _ _)Before)Warm).
assert(Lift:(child_access_rows fin warm_floor child a b /\
(forall x,w2n heap_limit<=w2n x ->memory fin x=memory en x)) ->
child_access_rows v warm_floor child a b /\(forall x,w2n heap_limit<=w2n x ->memory v x=memory u x)).
{ intros(Rows & High);split.
- exact(rollback_rows_same_heap fin v warm_floor child a b (f_equal (@memory _ _)After)(f_equal (@memaddrs _ _)After)(f_equal (@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At & Del)|(At & SetRun & V)].
all:assert(Known:known_journal_table en tx(table_address outer)rows tab key);
[destruct Allowed as[(off & Ix & Slot)|[Eq|Reg]];
[left;exists off;split;[exact Ix|];
refine(restored_tx_slot u en tx log off tab _ _ _ Entry Slot);
[pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qz1c8.reached_domain _ _ _ _ At)]
|right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(child_rows_journal_target en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(rollback_table_child_rows_framed en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab (proj1(proj2(proj2(proj2(proj2 Den))))) Fit(path_mapped _ _ _ _ Mu At) ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(child_rows_journal_target en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(rollback_table_child_rows_framed en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab (proj1(proj2(proj2(proj2(proj2 Den))))) Fit(path_mapped _ _ _ _ Mu At) ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.

Lemma owning_same_frame {F}(x y:state 64 F)bs tx msg fence first owns i:
state_frame y=state_frame(set_global journal_key(ValWord i)x) ->
runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning y bs tx msg fence first owns.
Proof.
intros Fr(hp & old & fresh & warm & H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with |-context[if ?c then _ else _]=>destruct c as[E|E] end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(represents_block_row x base)specs items ->List.Forall2(represents_block_row y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items ((Ma & Ce) & W) All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold gas_cell in *;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold heap_ptr_at in *.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(runtime_group_data_frame x y hp hp _ _ Gr (N.le_refl _) Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.

(* The rollback loop on a live state. At each actual head the inner rows are those of that head's own directory. *)
Theorem live_replay_heads {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:
let builder:=BuilderKeyBuffer buf in
mapped e ->caller_table_links e ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
frame_record child ->child_message_links e child msg ->nested_child_rows e child ->
witer Qz260.journal_guard journal_body e last ->
nested_child_rows last child /\(forall x,w2n heap_limit<=w2n x ->memory last x=memory e x) /\
mapped last /\caller_table_links last /\child_message_links last child msg /\
rollback_live last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml (h0 & a & b & Room & Seed) W.
pose proof Live as(rn & prior & L & Rn & Cap & Dir & Hist & Rt & Own & Ext & Cv).
assert(Low:88<=w2n log /\88<=w2n tx /\w2n tx+72<=w2n address /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ destruct Bounds as(Before & After & Bo & Arr & _).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2 & os2 & fs2 & ws2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1 & os1 & fs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow & TxLow & Ord & Before & After & Regs).
assert(Heads:forall w,witer Qz260.journal_guard journal_body e w ->
mapped w /\caller_table_links w /\(forall x,w2n heap_limit<=w2n x ->memory w x=memory e x) /\child_message_links w child msg /\
rollback_live w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw & Lw & Pw & _ & Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(journal_message_links e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml) _)))).
exact(restore_head_live e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer Qz260.journal_guard journal_body e w ->child_access_rows w h child a b ->
exists top,heap_ptr_at w top /\child_access_rows w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_ & _ & _ & (Ac & St) & (_ & _ & Lw & _ & _ & _ & _ & Rw & _ & Ew & _)).
pose proof(own_inner_rows w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top & _ & _ & _ & Ht & _);exists top;split;[exact Ht|].
exact(rebase_child_rows_to_runtime w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer Qz260.journal_guard journal_body e w ->exists h,child_access_rows w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h & R);destruct(Rebase w h Wi R)as(top & Ht & Rt0).
destruct(Heads w Wi)as(Mw & _ & _ & Lk & Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(byte_flow_sound journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(rollback_live_frame w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count & pr & Lw & Cw & Capw & Dw & Hw & Rw & _ & Ew & Cvw).
destruct(journal_guard_live w wv G Nz)as(snap & value & _ & Found & Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(live_replay_iteration_rows (dec_clock w) u tx first log(n2w 0)address pr count count child top a b
Mw Ord Capw Ht Fc Cw _ Dw Hw (rollback_rows_same_heap w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0) _ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(dir_ext_from_ext (dec_clock w) bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_ & _ & _ & _ & Hn & _ & _ & _ & (_ & _ & Rk & _) & _).
pose proof(own_inner_rows (dec_clock w) bs pl rows n bo arr tx log builder msg fence first _ Rw (Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(table_bytes r=32))rws)).
split;[exact(owning_same_frame (dec_clock w) en bs tx msg fence first _ _ Fr G2)|split].
+ intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+ assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h & R);destruct(Heads last W)as(Ml' & Ll & High & Lk & Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.

Lemma live_replay_data_frame {F}(x y:state 64 F)child:state_frame y=state_frame x ->live_replay_data x child ->live_replay_data y child.
Proof.
intros E(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(caller_table_links_frame x y E Links)(conj Bounds(conj(rollback_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live)
(conj Fc(child_message_links_frame x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem live_replay_keeps {F}(e last:state 64 F)child:
mapped e ->live_replay_data e child ->nested_child_rows e child ->witer Qz260.journal_guard journal_body e last ->
nested_child_rows last child /\(forall x,w2n heap_limit<=w2n x ->memory last x=memory e x) /\live_replay_data last child.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml) Seed W.
destruct(live_replay_heads e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R & High & _ & Ll & Lk & Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End Qz1a82.

Module Qz1a83.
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
Import Qz9b4 Qz31f Qz12c7.
Lemma epilogue_restore_frame {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qz455.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->Qz7e.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->P call ->P z) ->
evaluate(Qz455.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qz455.epilogue_call s(function_body guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)].
exists vs;exact(conj Args(conj L(returned_discard_has_clock _ _ _ _ Run))). }
cbv[function_body guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:state_frame(set_locals(locals s)z)=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _ (If ?g ?a ?b) _=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out (set_locals(locals en)out) eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site (conj eq_refl eq_refl) _ E _ (Move en (set_locals locals2(dec_clock en)) eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(returned_discard_has_clock _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.
End Qz1a83.

Module Qz1a84.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz4b.
Import Qzdb Qz5 Qzdd7 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qze1d Qz162.
Import Qz1615 Qz67b Qz1614.
Import Qz1618.
Import Qz1640.
(* A directory may carry rows not used as storage pointers. Keeping only
   32-byte rows exposes exactly the registered tables, so the frame need
   not protect unrelated entries when the warm tables are truncated. *)
Lemma storage_only {F}(s:state 64 F) tx hp log buf outer rows:
let xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows in
transaction_storage_directory s tx hp log buf outer rows ->
transaction_storage_directory s tx hp log buf outer xs /\
(forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
Proof.
intros xs (Ts & Slot & Base & Al & H & Max & J & Cap & (Ro & Lo & Items & Ne) & ns & next & N1 & N2 & Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
{ intro ptr;split;intros(r & I & E & Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+ intros r I;exact(Items r(Sub r I)).
+ intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.

Theorem cold_journal_frame {F}(s t:state 64 F)tx floor log buf address prior count hp stop:
full_journal_directory s tx floor log buf address prior count ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
(forall r,truncate_row s hp r ->
(gas_cell s tx 32=Word(table_address r) \/ registered_storage_table prior(table_address r)) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
full_journal_directory t tx floor log buf address prior count.
Proof.
intros(h & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner) H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_ & (_ & Slot) & _ & Al & P & Lim & _ & _ & (R & _ & Items & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D & Eq).
set(xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows)in *.
assert(Key:forall r,retained_journal_keys s log count hp r ->retained_journal_keys t log count stop r).
{ intros r;apply(retained_keys_transport s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt [->| ->];apply Jc;lia.
- intros k (endp & A & B & C & Dk & E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(transaction_storage_directory_frame s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] A.
+ exact(TxK a A).
+ exact(Rows outer R(or_introl Slot)b len a Seg A).
+ apply filter_In in I as(I & Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p & P & RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I & _);destruct(Inner r I)as(L & K);exact(conj L(Key r K)).
Qed.
End Qz1a84.

Module Qz1a85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz9fd Qz67b Qzdb Qz3.
Open Scope N_scope.
Import Qz171c.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzefa.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz260 Qzd57 Qzdd7.
Import Qz191e Qzd66 Qz1a56.
Import Qz1a84 Qz172a Qz1715 Qz11fa Qze1d Qz46.
Import Qz191d Qz15e6 Qz1640 Qz1622 Qz1639 Qzd6c.
Definition floored_rows {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=
exists prior,(
exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p)) /\pointer_floor lo prior.

(* Keep the same rows so clients can retain separation predicates
   proved for each row, even when the storage registry is existential. *)
Theorem cold_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et & Row).
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Member:forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q
(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto) Slot R)|left].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.

Theorem floored_cold_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End Qz1a85.

Module Qz1a86.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.


Import alignment.
Import Base.
Import words alignment.



Import Qzd6b Qzc2d Qz1a42 Qz6b5 Qz13e7 Qzd62 Qz14e9 Qz14e8 Qz1550 Qz6b3 Qzdb Qz14e7 Qzd64 Qz11fa Qz17 Qza4 Qzc30 Qzd63 Qzefa Qz19b7 Qzdea Qzd6c Qz1552 Qz67b Qz9fd Qz1a40 Qz162 Qz9f7 Qzd66 Qz889 Qz1444 Qz4b.
Open Scope N_scope.
Theorem key_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
(forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(reusable_rows_unique s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(reusable_rows_unique s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:instance_ready t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(Cap b len Seg);destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ exact BlockWord.
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.

Import lemmas.
Import panLang.
Import Parameters.


(* A return buffer may overlap untracked heap words. Keep just the two
   index frontiers and the locations used to interpret the table rows. *)
Theorem beacon_post_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first top old fresh warm ->
(forall r b len a,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & Wt & _).
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0 & o & f & w & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O1 & F1 & W1 & G1 & U & Bounds).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(reusable_rows_unique s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(reusable_rows_unique s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(reusable_rows_unique s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj (proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj (N.le_trans _ _ _ FH (proj1 Span)) _)))))))).
destruct Post as(_ & _ & _ & _ & _ & _ & _ & _ & BG' & TG' & _).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _ (conj U _))))))).
+ exact(runtime_group_data_frame s t hp top _ _ G1 (proj1 Span) Dom Be LK).
+ intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(key_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span) ltac:(lia) BsTx Ac (Names false) Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a (in_or_app _ _ _(or_introl I)) Seg C).
+ assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span) W eq_refl Dom Be).
intros b len a Seg C;destruct(instance_span s hp st b len (conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.

Theorem beacon_key_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(beacon_post_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm
M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.

Lemma beacon_key_buffer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns (k:word 64) size:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) ->
(exists b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len /\
w2n b<=w2n k /\w2n k+size<=w2n b+len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n k)size ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair (hp & old & fresh & warm & Lay) FL Arr Tx High Gap (b & len & R & Low & End) G D B W.
pose proof Lay as(H & A & Cap & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm
M Pair Lay _ A (conj(N.le_refl _)Cap) _ _ _ _ D B FL Arr Tx _ _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a [Bs|[T|[Msg|(r & c & l & I & Seg & Cell)]]];apply W;unfold contained_word in *;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold segment_apart in Apart;lia.
Qed.
End Qz1a86.

Module Qz1a87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzdb Qz3 Qz172a Qz1715 Qz1a85 Qz1a84 Qz46 Qzd57 Qzdd7 Qz260 Qz11fa Qzefa Qz67b Qz9fd Qze1d.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

(* A query can update the read indexes and the warm tables. Only the
   journal's mutable transaction tables and registered inner rows need
   their existing segments to remain byte-for-byte unchanged. *)
Definition mutable_cells {F}(s t:state 64 F)tx hp:=
forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.

Theorem query_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
mutable_cells s t tx hp ->
(forall r,List.In r L ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R [Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto) Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.
End Qz1a87.

Module Qz1a88.
Import Base.
Import words.
Import panSem.
Import Qz1715 Qz11fa Qzd6c Qzd6b Qzd63 Qzdea Qz9fd Qz67b Qz9f7.
Open Scope N_scope.

Theorem runtime_group_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)group ->
List.In r group ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base & _ & Stride & Ready) & Sep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Seg)as(Low & Width & End).
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sep (n2w 88) _ b len Prefix Seg)as Apart.
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.

Theorem extended_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
List.In r(L++(old++fresh)++warm) ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group & _).
eapply runtime_group_row_above_block;[exact Group|exact Member|exact Seg].
Qed.

Import Qz177c Qz171d Qz162 Qz4b Qze1d Qz1612 Qz1614 Qzdb Qz183 Qz186.

Theorem rollback_footprint_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n log ->wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n bs<=w2n a.
Proof.
intros(hp & old & fresh & warm & Layout) Log Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qz1a88.

Module Qz1a89.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

(* a union into a group member outside the block rows (an inner storage table) keeps top_state; the
   destination is replaced by its new arrays and every other member's segments are unchanged *)
Theorem inner_union_step {F}(initial s en fin t:state 64 F) hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached Qz1d.entry_call initial union_body en ->
state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
exists h a,w2n hp<=w2n h /\top_state t h owns bs ts arr old(o1++replace_arrays dst a::o2) /\
instance_ready t h(replace_arrays dst a) /\
forall b n x,other_segments owns(old++o1++o2)b n ->contained_word b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst)by(change(instance_ready(state_frame en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(state_frame t)=be(state_frame s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++replace_arrays dst a::o2).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
assert(ReadyT:instance_ready t h(replace_arrays dst a))
by(change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
assert(Cell:gas_cell t ts(record_offset spec)=Word(table_address q)).
{ unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(replace_arrays dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:instance_ready s hp r)by exact(ReadyOld r I).
destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qz1a89.

Module Qz1a8a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Import Qz19b1 Qz15c Qz157 Qz183 Qz663 Qz15b Qz153 Qz49.
Open Scope N_scope.
Local Opaque guest_table guestAst.

(* what htab_item reads: below the count, the order slot names a node whose value field is P *)
Definition item_values {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=
exists count order nodes,leaf_table_slot s tab 24 count /\leaf_table_slot s tab 48 order /\leaf_table_slot s tab 40 nodes /\
forall j,w2n j<w2n count ->exists i v,memory s(order_slot order j)=panSem.Word i /\
memory s(node_field_word nodes i(n2w 8))=panSem.Word v /\P v.

Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Opaque evaluate.

Lemma loaded_word {F}(s:state 64 F) e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->
eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite M in L;injection L as <-;reflexivity|discriminate L].
Qed.

Theorem item_tail_value {F} (s t:state 64 F) tab nodes ord index leaf w ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
memory s(node_field_word nodes leaf(n2w 8))=Word w ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I [ND NC] O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s))) in *.
assert(Ta:has_word a(strlit "t")tab) by(do 3(apply bind_other;[discriminate|]);exact T).
assert(La:has_word a(strlit "leaf")leaf) by(do 2(apply bind_other;[discriminate|]);apply bind_same).
assert(A:eval a(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)])
=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ cbn [eval extra.OPT_MMAP];rewrite(header_read_at a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v) in V.
pose proof(loaded_word a _ _ w v A Val V) as ->.
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
eexists;reflexivity.
Qed.

(* the item-to-member bridge: a nonzero flag from htab_item returns a value named below the count *)



Lemma item_values_frame {F}(s t:state 64 F) tab P:
memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->item_values s tab P ->item_values t tab P.
Proof.
intros D Mem (count & order & nodes & (CD & CC) & (OD & OC) & (ND & NC) & Each).
exists count,order,nodes;unfold leaf_table_slot,gas_cell in *;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i & v & A & B & Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qz1a8a.

Module Qz1a8b.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Import Qz19b1 Qz15c Qz157 Qz183 Qz663 Qz15b Qz153 Qz49.
Open Scope N_scope.
Import Qz1a8a Qz13d9 Qz65c Qz2f4 Qz15d9.
Import Qz65a Qz82e Qz68d Qz516.
Local Opaque guest_table guestAst.

(* the loop body is the htab_item declaration over the outer local; no merge helper contains it *)
Definition storage_site_mark(p:prog 64):=match p with
|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer")
|_=>false end.
Example storage_local_checks:
forallb(excluded_entry storage_site_mark merge_helper)(functions guestAst)=true /\
local_path_check(strlit "outer")merge_helper storage_loop=true /\local_path_check(strlit "bouter")merge_helper storage_loop=true /\
storage_site_mark storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=merge_iteration.
Proof. reflexivity. Qed.

Definition outer_arg:exp 64:=match after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition bouter_arg:exp 64:=match dec_body after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition cap_arg:exp 64:=match dec_body(dec_body after_direct_unions) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition index_arg:exp 64:=match dec_body(dec_body(dec_body after_direct_unions)) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Example storage_declarations:
after_direct_unions=Dec(strlit "outer")One outer_arg(Dec(strlit "bouter")One bouter_arg
(Dec(strlit "cap")One cap_arg(Dec(strlit "i")One index_arg storage_seq))) /\
outer_arg=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\
bouter_arg=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma storage_body_locals {F}(s4 s:state 64 F) k:
code s4=guest_table ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->
FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed & Lo & Lb & Mark).
destruct K as[-> | ->].
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.

(* the loop theorem with the declared outer and bouter values: the body obligation may read both locals *)
Theorem storage_loop_located {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
(forall o b,eval y outer_arg=Some o ->eval y bouter_arg=Some b ->P o b(state_frame y) /\
forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->
FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->normal_control r ->
P o b(state_frame s) ->P o b(state_frame t)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(state_frame z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_ & Sq & Sl & Se).
destruct storage_declarations as(S1 & _ & _).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & O1 & _ & R1 & E1 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & O2 & _ & R2 & E2 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
assert(Ob:eval y bouter_arg=Some v2)by(rewrite <-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py & Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y)))) in *.
assert(C4:code s4=guest_table)by exact(path_code _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:normal_frame storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(reached_trans _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(storage_body_locals s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(storage_body_locals s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(normal_frame_loop storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite <-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(state_frame u));exact(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Lemma state_cell_value {F}(s:state 64 F) g base w:
FLOOKUP(globals s)g=Some(ValWord base) ->
eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->gas_cell s base 32=panSem.Word w.
Proof.
intros G Read;apply(read_cell_word s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

(* the storage-loop invariant for the declared locals: values stored in the bouter table and the
   values htab_item reads from the outer table are grouped tables *)
End Qz1a8b.

Module Qz1a8c.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Import Qz19b1 Qz15c Qz157 Qz183 Qz663 Qz15b Qz153 Qz49.
Open Scope N_scope.
Import Qz1a8a Qz1a8b Qz15d9 Qz15d6 Qz65a Qz659 Qz7e Qz52 Qz50 Qz68d Qz663.
Local Opaque guest_table guestAst evaluate.

Example item_read_only:read_only no_reads(function_body guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.

(* htab_item returns either the empty item or a hit whose value is named by item_values *)



(* the located invariant together with the grouped item value about to be merged *)



Lemma tail_cases {F}(u z:state 64 F) r:
evaluate(merge_item_tail,u)=(r,z) ->normal_control r ->
state_frame z=state_frame u \/
exists w r1 z1,eval u merge_item_guard=Some(ValWord w) /\w<>n2w 0 /\
evaluate(get_outer_entry,u)=(r1,z1) /\normal_control r1 /\state_frame z=state_frame z1.
Proof.
intros E N;unfold merge_item_tail in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If merge_item_guard get_outer_entry Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u merge_item_guard)as[[[w]| | ]|]eqn:G;
try solve[injection B as <- <-;injection E as <- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+ injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+ exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as <- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
Qed.




Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.

(* one iteration of the merge storage loop keeps the located invariant once the lookup arm does:
   htab_item is read-only, a zero flag skips the arm, and a hit names a grouped value *)
End Qz1a8c.

Module Qz1a8d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186 Qzdb.
Import lemmas.
Import Qz1a8a Qz1a8b Qz1a8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* item_values of a ready table read only its header, its order slots below the count and the value
   fields of live nodes, so it survives writes that keep the table's segments *)
Lemma item_values_segment_frame {F}(s t:state 64 F)hp r P:
item_values s(table_address r)P ->reusable_instance_ready t hp r ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
item_values t(table_address r)P.
Proof.
intros(count & order & nodes & C & O & N & Each)(Base & W & Wide & Rep) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
pose proof(reusable_table_contents_segments t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min & _ & _ & _ & End & pos & next & live & slots & Lay & _ & _ & _ & Next & Live & Shape).
destruct Lay as((Head & NodeEnd & OrderEnd) & _ & _ & Pc & _ & _ & _ & _ & Nd & Count & Ord).
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia) C)as Ct;pose proof(Slot 48 _ ltac:(lia) O)as Ot;pose proof(Slot 40 _ ltac:(lia) N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty & _)|(_ & root & tag & Index & _)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows);destruct(Rows j I)as(i & Select & L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0 & v & Get & Val & Pv).
assert(OrdKeep:memory t(order_slot(array_order a)j)=memory s(order_slot(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold contained_word,order_slot;fold a;rewrite <-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as <-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite <-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;fold a;rewrite(bounded_node_field _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8 || idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.

Import Qz696 Qz68e Qz5c5 Qz5bb Qz17c.
Import Qze15 Qze54 Qz161.
Import Qz663 Qz15ce Qz15d9 Qz15d6 Qz659 Qz65a Qz52 Qz50 Qz68d Qz19b1.

(* a hit of htab_item also names an indexed row key of the table *)
Lemma item_result_key {F}(s t:state 64 F) tab index keys stride P ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->item_values s tab P ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w /\indexed_row_key s tab key.
Proof.
intros T I K S (count & order & nodes & C & O & N & Each) Run.
destruct(item_return_cases s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(item_tail_value s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k & ->).
destruct(item_tail_key s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v & Ev).
injection Ev as -> _.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.

(* a ready table whose allocated terminals are owned has owned outer values *)
Lemma owned_outer_values {F}(s:state 64 F)hp r P:
instance_ready s hp r ->owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w P ->
outer_values s(table_address r)P.
Proof.
intros(_ & _ & _ & Cont)(nodes & next' & N40 & N64 & Alloc).
destruct Cont as(_ & _ & _ & _ & _ & [(_ & _ & Empty)|(pos & next & RR & _)]);[left;exact Empty|right].
pose proof RR as((Lay & Head) & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_ & Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as <-.
apply(routed_terminal_values _ _ _ _ _ _ _ _ _ _ P RR).
rewrite <-word_mul_n2w;exact Alloc.
Qed.

(* the typed storage-loop invariant: Src is the fixed set of transaction inner tables named by the
   transaction outer table; every value stored in the bouter table is an insertion-ready 32-byte
   member outside Src and other than the transaction outer table *)
Definition inner_member(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qz9fd.table_address q=v /\table_bytes q=32.
Definition resident_member {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qz9fd.table_address q=v /\table_bytes q=32 /\instance_ready s hp q.
Definition typed_inv {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=
exists h old others(Src:word 64->Prop) bw ow,top_state s h owns bs ts arr old others /\
b=ValWord bw /\gas_cell s bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).
Definition typed_frame_inv {F} owns bs ts arr o b(s:state 64 F):=exists x,state_frame x=state_frame s /\typed_inv owns bs ts arr o b x.

Lemma typed_frame_closed {F} owns bs ts arr o b(s t:state 64 F):
state_frame t=state_frame s ->typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof. intros E(x & Fx & I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.

(* the typed invariant with the hit about to be merged: its key row and its grouped source *)
Definition typed_arm_inv {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=
exists x h old others(Src:word 64->Prop) bw ow,state_frame x=state_frame s /\top_state x h owns bs ts arr old others /\
b=ValWord bw /\gas_cell x bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell x ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table x bw(n2w 20*n2w 8)%w(fun v=>resident_member x h others v /\~Src v /\v<>ow) /\
item_values x ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty x r) /\
Src src /\indexed_row_key x ow key.

Lemma ready_key_slots {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->
exists keys stride,leaf_table_slot s(table_address r)32 keys /\leaf_table_slot s(table_address r)8 stride.
Proof.
intros(_ & _ & _ & Rep);destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & S8 & S32 & _ & _ & _);do 2 eexists;exact(conj S32 S8).
Qed.

(* the transaction outer table (ts+32) is a ready member of the group *)
Lemma tx_outer_member {F}(s:state 64 F)h owns bs ts arr old others ow:
top_state s h owns bs ts arr old others ->gas_cell s ts 32=panSem.Word ow ->
exists q,List.In q others /\table_address q=ow /\reusable_instance_ready s h q.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & _ & Tx & _ & (Items & _) & _).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q & In & ((_ & Slot) & _)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.

Lemma frame_memory {F}(x y:state 64 F):state_frame x=state_frame y ->memaddrs y=memaddrs x /\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.

Lemma slot_same {F}(x y:state 64 F) tab off v:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->leaf_table_slot x tab off v ->leaf_table_slot y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold gas_cell in *;rewrite M;exact C]. Qed.

Lemma row_key_same {F}(x y:state 64 F) tab key:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->indexed_row_key x tab key ->indexed_row_key y tab key.
Proof.
intros D M(i & count & keys & stride & ord & leaf & C & L & K & S & O & Cell & E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|
split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.

(* one iteration keeps the typed invariant once the lookup arm does *)
Theorem typed_iteration_to_lookup {F}(root:prog 64)(start:state 64 F) owns bs ts arr o b:
code start=guest_table ->
(forall u v r flag key src,reached root start get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->normal_control r ->
typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(path_code _ _ C0 _ _ R)as C.
unfold merge_iteration in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz7e.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(merge_item_arguments s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(merge_item_tail,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qz1a8c.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Ru:reached root start merge_item_tail u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',state_frame z'=state_frame u ->typed_frame_inv owns bs ts arr o b(state_frame z')).
{ intros z' Fz;apply(typed_frame_closed _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(tail_cases u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[change(typed_frame_inv owns bs ts arr o b(state_frame z));exact(Back z Fz)|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(ready_key_slots x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start get_outer_entry u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ get_outer_entry panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(typed_frame_inv owns bs ts arr o b(state_frame z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qz1a8c.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)].
Qed.

(* linked-or-empty of a ready table survives writes that keep its segments *)
Lemma linked_segment_frame {F}(s t:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->linked_or_empty t r.
Proof.
intros(Base & W & Wide & Cont)L Dom Byte Keep.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Head:w2n(table_address r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay & _ & _)|(pos' & next' & ((Lay & _) & _) & _)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos & next & live & tag & slots & root & P & Lr)].
- left;unfold root_known_empty,gas_cell in *;rewrite <-Empty;apply(Keep(table_address r)88);[left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(linked_row_frame s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qz1a8d.

Module Qz1a8e.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).




Lemma get_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz7e.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->
body=get_body /\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[bw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Import Qz696 Qz68e Qz5c5 Qz5bb Qz17c Qz159 Qz157 Qz162 Qz186.

(* owned terminals of a ready table survive writes that keep the table's segments *)
Lemma owned_terminal_segment_frame {F}(s t:state 64 F)hp r bits P:
instance_ready s hp r ->owned_terminal_table s(table_address r)bits P ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
owned_terminal_table t(table_address r)bits P.
Proof.
intros(Base & W & Wide & Cont)(nodes & nx & N40 & N64 & Alloc) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Ranges:array_ranges(table_address r)(array_nodes a)(array_order a)cap /\
exists next,node_header s(table_address r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1 /\
leaf_table_slot s(table_address r)40(array_nodes a)).
{ destruct Shape as[(Lay & Hd & _)|(pos & next & ((Lay & Hd) & _) & Nx & _)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns. }
destruct Ranges as((Head & NodeEnd & OrderEnd) & next & Hd & Nx & Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_ & Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as <-.
assert(Slot:forall off v,off+8<=88 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->
memory t(node_field_word(array_nodes a)i(n2w off))=memory s(node_field_word(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;rewrite(bounded_node_field _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia) N40)|split;[exact(Slot 64 _ ltac:(lia) N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold node_link in *;
[rewrite <-NodeKeep by lia;exact L24|rewrite <-NodeKeep by lia;exact L8].
Qed.

Lemma ready_member_kept {F}(s t:state 64 F)hp h q:
instance_ready s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments q b n ->contained_word b n a ->memory t a=memory s a) ->instance_ready t h q.
Proof.
intros(Base & W & Wide & Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.

(* the block storage outer table (bs+32) is a ready block row *)
Lemma bouter_row {F}(s:state 64 F)h owns bs ts arr old others bw:
top_state s h owns bs ts arr old others ->gas_cell s bs 32=panSem.Word bw ->
exists rb,List.In rb old /\table_address rb=bw /\table_bytes rb=20 /\instance_ready s h rb.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & ((_ & Slot) & Bytes & _)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.

Lemma union_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz7e.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->
body=union_body /\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\
FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[dw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Lemma outer_values_same_frame {F}(x y:state 64 F) tab P:
state_frame x=state_frame y ->outer_values x tab P ->outer_values y tab P.
Proof. intros E O;change(outer_values(state_frame y)tab P);rewrite <-E;exact O. Qed.

Lemma owned_mono {F}(s:state 64 F) tab bits(P Q:word 64->Prop):
(forall v,P v ->Q v) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof. intros PQ(nodes & next & N & X & A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.

Lemma member_replace(o1 o2:list table_instance) q a q':
List.In q'(o1++q::o2) ->
(q'=q /\List.In(replace_arrays q a)(o1++replace_arrays q a::o2)) \/(q'<>q /\List.In q'(o1++o2) /\List.In q'(o1++replace_arrays q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.

Lemma flookup_set_same {F}(x:state 64 F) k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma flookup_set_other {F}(x:state 64 F) k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.

Lemma owned_cell_kept {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:
top_state s hp owns bs ts arr old others ->owns base len ->off+8<=len ->
(forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) O Small Keep.
destruct(Bounds base len O)as(Lo & _ & Up).
unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.

(* the lookup arm of one storage iteration: a hit unions the item's source into the grouped inner
   table named by the bouter table; the miss branch is left as an explicit obligation *)
Import Qz1654.
Definition miss_obligation {F}(initial:state 64 F) owns bs ts arr o b:=
forall u2 v2 r2 flag key src,reached Qz1d.entry_call initial select_and_union u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 select_inner=Some(ValWord(n2w 1)) ->
evaluate(select_and_union,u2)=(r2,v2) ->normal_control r2 ->
typed_arm_inv owns bs ts arr o b key src(state_frame u2) ->typed_frame_inv owns bs ts arr o b(state_frame v2) /\owns_kept owns(state_frame u2)(state_frame v2).

Theorem lookup_arm_words {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached Qz1d.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v) /\owns_kept owns(state_frame u)(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
pose proof R as R0;unfold get_outer_entry in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz7e.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(get_arguments u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ get_inner_cont u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(shaped_pair m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(get_inner_cont,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached Qz1d.entry_call initial get_inner_cont u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:state_frame g0=state_frame eg)by exact(get_return_frame eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached Qz1d.entry_call initial select_and_union u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))select_and_union u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold get_inner_cont in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with select_and_union in Cont.
destruct(evaluate(select_and_union,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(typed_frame_inv owns bs ts arr o b(state_frame z2) /\owns_kept owns(state_frame u)(state_frame z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite flookup_set_other by congruence;rewrite flookup_set_other by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite flookup_set_other by discriminate;apply flookup_set_same. }
assert(G:eval u2 select_inner=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold select_inner;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{ (* miss *)
assert(Back:state_frame u=state_frame u2)by(change(state_frame u=state_frame g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(state_frame u=state_frame g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold select_and_union in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold existing_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite flookup_set_same;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached Qz1d.entry_call initial inner_union_call u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=guest_table)by exact(path_code _ _ (proj1 M) _ _ Ru3).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:Qz7e.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fin) /\owns_kept owns(state_frame u)(state_frame fin)).
assert(Ren:reached Qz1d.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:state_frame u3=state_frame u)by(change(state_frame g0=state_frame u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:state_frame en2=state_frame x0)by(rewrite Fx;change(state_frame u3=state_frame u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:outer_values x0 bw P).
{ pose proof(owned_outer_values x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:outer_values eg bw P)by(apply(outer_values_same_frame x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(lookup_return_value eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(outer_hit_owned eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite flookup_set_same in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite flookup_set_other by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:has_word en2(strlit "src")(table_address qs))by(unfold has_word;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:has_word en2(strlit "dst")(table_address q))by(unfold has_word;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(inner_union_step initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer
ltac:(rewrite Bqs,Bq;reflexivity) Rq T Run2)as(h' & a & Grow & T2 & Ready2 & Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OB & OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++replace_arrays q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia) Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' & Iq' & A' & B') & Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & _ & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(owned_mono fin bw _ P);[|rewrite <-Arb;apply(owned_terminal_segment_frame x0 fin h rb _ P Rrb);
[rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' & Iq' & A' & B' & R') & NS & NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & I1 & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(ready_member_kept x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_ & _ & _ & _ & _ & _ & _ & ReadyOld & _).
split;[|intros r' Ir Ar;apply(linked_segment_frame x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(tx_outer_member fin h' owns bs ts arr old _ ow T2
ltac:(rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co))as(qt & Iqt & Aqt & Rqt).
rewrite <-Aqt;apply(item_values_segment_frame x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite <-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.


Theorem lookup_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached Qz1d.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(lookup_arm_words initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qz1a8e.

Module Qz1a8f.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1a8e Qz15d5 Qz6ac Qz684 Qz2f5 Qz15d0.
Import Permutation.

Example new_keeps_records:
keeps_key(strlit "ts")ts_keepers(function_body guestFn_htab_new)=true /\
keeps_key(strlit "bs")after_init_name(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma top_heap_base {F}(s:state 64 F)hp owns bs ts arr old others:
top_state s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & _).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base & _ & Wide & Cont).
destruct(table_contents_segments s hp _ _ _ _ Cont Base Wide(table_address rb)88 ltac:(left;auto))as(_ & _ & Up);lia.
Qed.

(* the miss allocation (htab_new for binner) keeps top_state with the fresh inner table added *)
Theorem alloc_step {F}(s t:state 64 F) hp owns bs ts arr old others:
mapped s ->top_state s hp owns bs ts arr old others ->evaluate(allocate_merge_inner,s)=(None,t) ->
exists top dst,w2n hp+88<=w2n top /\top_state t top owns bs ts arr old(dst::others) /\
FLOOKUP(locals t)(strlit "binner")=Some(ValWord(table_address dst)) /\table_address dst=hp /\table_bytes dst=32 /\
instance_ready t top dst /\(forall r,List.In r(old++others) ->table_address r<>hp) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Run.
pose proof(top_heap_base s hp owns bs ts arr old others T)as Base.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
set(owns':=fun b n=>owns b n \/merge_gap bs arr b n).
assert(Grp':reusable_instance_group s hp owns'(old++others))by exact(proj2(reusable_group_with_gap s hp owns(merge_gap bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)
by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold receipt_region_size;lia]).
destruct(merge_allocates_separated_inner s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)
as(top & dst & Ht & At & Range & Hw & Adr & Bd & Sd & Rd & Ne & Grp2).
destruct(returning_local_call s t(Some(strlit "binner"))_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & _).
set(en:=set_locals ls(dec_clock s))in *.
assert(Men:mapped en)by exact M.
assert(Hen:heap_ptr_at en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(constructor_heap_prefix en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(state_frame t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(state_frame t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(run_keeps_key _ _ (proj1 union_keeps_records)(function_body guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply Below.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(reusable_group_with_gap t top owns(merge_gap bs arr)_)Grp2)as(G1 & G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(block_record_offsets spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B & W & Wide & Cont).
apply(ready_member_kept s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(table_contents_segments s hp _ _ _ _ Cont B Wide b n Seg)as(_ & _ & Up).
unfold contained_word in Cw;lia. }
split.
{ apply(group_same t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite <-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r & Ar & Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite <-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Qz15f9 Qz67c Qz17c4 Qz15ce Qz15df Qze1d Qz67e Qze15 Qzdea Qz649 Qz66e Qz696 Qz159 Qz15cf Qz679 Qz66d.
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Example set_keeps_records:
keeps_key(strlit "ts")ts_keepers set_body=true /\keeps_key(strlit "bs")after_init_name set_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma nodup_app_apart {A B}(f:A->B) l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.

Lemma owned_same {F}(x y:state 64 F) tab bits P:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->owned_terminal_table x tab bits P ->owned_terminal_table y tab bits P.
Proof.
intros D Mm(nodes & next & N & X & A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold node_link in *;rewrite <-Mm;assumption.
Qed.

(* htab_set publishing the fresh inner table in the bouter row keeps top_state, the linked row and the
   owned terminals, and keeps every other member's segments *)
Theorem publish_step {F}(w en fin:state 64 F) top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):
mapped en ->state_frame en=state_frame w ->
top_state w top owns bs ts arr(pre++rb::post)others ->
linked_or_empty w rb ->owned_terminal_table w(table_address rb)(n2w 20*n2w 8)%w Q ->Q value ->table_bytes rb=20 ->
List.In qt others ->table_bytes qt=20 ->indexed_row_key w(table_address qt)key ->
has_word en(strlit "t")(table_address rb) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->
exists stop new,w2n top<=w2n stop /\top_state fin stop owns bs ts arr(pre++replace_arrays rb new::post)others /\
linked_or_empty fin(replace_arrays rb new) /\owned_terminal_table fin(table_address rb)(n2w 20*n2w 8)%w Q /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory fin x=memory w x) /\
memaddrs fin=memaddrs w /\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Tp & OB & OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Fen;exact H).
assert(ReadyRb:instance_ready en top rb).
{ change(instance_ready(state_frame en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en top owns(rb::rows)).
{ apply(reusable_rows_same_frame w en top owns _ Fen);exact(group_same w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address rb<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
assert(Rqt:reusable_instance_ready w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(indexed_row_key_owned w top qt key Rqt Key)as(Fit & Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,query_words key(table_bytes rb)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b & n & Seg & Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(reusable_insert_keeps_gap en fin top owns(merge_gap bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query
ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)
as(stop & new & Hf & Af & Range & _ & Rd2 & Grp2 & Gap2 & Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
(* the valued setter on the same run *)
assert(Trunc:truncate_row en top rb).
{ apply(truncate_row_data w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_ & _ & _ & _ & _ & _ & _ & _ & Shape);rewrite <-Brb.
destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];destruct Lay as(_ & _ & _ & _ & S & _);exact S. }
assert(RQ:resident_table_query(table_address rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb))
(array_order(table_arrays_at rb))(array_capacity(table_arrays_at rb))(Qz9fd.table_stride rb)key 20).
{ apply resident_from_separation;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b & n & Seg & Cw).
destruct Rqt as(B & _ & Wide & Rc).
destruct(reusable_table_contents_segments w top _ _ _ _ Rc B Wide b n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b & n & Seg & (Lo & Up)).
assert(Ne:table_address rb<>table_address qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold table_regions,outside_array in Reg.
destruct Reg as[R|[R|[R|R]]];apply R;
[destruct(Ap b n(table_address rb)88 Seg ltac:(left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:owned_terminal_table en(table_address rb)(n2w(table_bytes rb)*n2w 8)%w Q)
by(rewrite Brb;exact(owned_same w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(valued_set_resident_key en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ) M Ht Hk Hv Qv OwnE Run)as(TR & Own2).
assert(LinkedT:linked_or_empty fin(replace_arrays rb new)).
{ destruct TR as[(Rr & L)|(nodes & order & stop' & _ & _ & (Rr & L))];
[rewrite(ready_same_reusable fin stop top(replace_arrays rb new)rb Rd2 Rr eq_refl);exact L|
rewrite(ready_same_reusable fin stop stop'(replace_arrays rb new)_ Rd2 Rr eq_refl);exact L]. }
(* top_state after the setter *)
assert(Slot:forall base len off',owns base len ->off'+8<=len ->gas_cell fin base off'=gas_cell w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++replace_arrays rb new::post).
assert(InEq2:forall x,List.In x(replace_arrays rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite <-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows w fin bs _ (pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(block_record_offsets spec I))].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[| exact Rd2|].
all:apply(ready_member_kept w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Qz1657.
Example htab_set_decl:FLOOKUP guest_table(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma set_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->
Qz7e.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->
body=set_body /\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\
FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\
FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_;_] [_;_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[tw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[kw ->]end.
match goal with H:snd (_,One)=shape_of c |- _=>destruct(shaped_one c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.

Lemma top_state_same_frame {F}(x y:state 64 F) h owns bs ts arr old others:
state_frame x=state_frame y ->top_state x h owns bs ts arr old others ->top_state y h owns bs ts arr old others.
Proof.
intros E(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & Rest).
destruct(frame_memory x y E)as(Dm & Mm).
split;[change(heap_ptr_at(state_frame y)h);rewrite <-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(state_frame y))(strlit "bs")=Some(ValWord bs));rewrite <-E;exact Bs.
- change(FLOOKUP(globals(state_frame y))(strlit "ts")=Some(ValWord ts));rewrite <-E;exact Ts.
- apply(List.Forall2_impl(R1:=represents_block_row x bs));[|exact Bind].
intros spec r(Sl & Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q & Iq & Sl & Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(reusable_rows_same_frame x y h owns _ (eq_sym E) Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.

Lemma call_normal_none {F}(s t:state 64 F) d f args r:
evaluate(Call(Some(d,None))f args,s)=(r,t) ->normal_control r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as <- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];
try solve[injection E as <- <-;first[exact(False_ind _ N)|reflexivity]];
destruct d as[[[] k]|];
repeat match type of E with context[if ?c then _ else _]=>destruct c end;
injection E as <- <-;first[exact(False_ind _ N)|reflexivity].
Qed.

Lemma nodup_middle_apart {A B}(f:A->B) pre x post rest r:
List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite <-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.

Example miss_names:fresh_publication=Seq allocate_merge_inner publish_merge_inner.
Proof. reflexivity. Qed.

Import Qz1654.
Theorem miss_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(path_code _ _ (proj1 M) _ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qz1a8c.one_nonzero X)|reflexivity]).
unfold select_and_union in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(allocate_merge_inner,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached Qz1d.entry_call initial(If select_inner fresh_publication existing_inner)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached Qz1d.entry_call initial fresh_publication u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ fresh_publication existing_inner u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached Qz1d.entry_call initial allocate_merge_inner u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached Qz1d.entry_call initial publish_merge_inner w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached Qz1d.entry_call initial inner_union_call w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:state_frame x0=state_frame u2)by(rewrite Fx;reflexivity).
destruct(frame_memory x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(top_state_same_frame x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
(* x0 to w1: everything below h is kept *)
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(reusable_table_contents_segments x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia. }
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:reusable_instance_ready x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
(* the publication call *)
pose proof(mapped_preserved _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=guest_table)by exact(proj1 Mw1).
unfold publish_merge_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:Qz7e.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(set_arguments w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>resident_member w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(owned_terminal_segment_frame x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:indexed_row_key w1(table_address qt)key)by(apply(indexed_row_key_frame x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:linked_or_empty w1 rb)by exact(linked_segment_frame x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
(* the union into the fresh inner table *)
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=guest_table)by exact(path_code _ _ (proj1 M) _ _ Runion).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:Qz7e.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fu) /\owns_kept owns(state_frame u2)(state_frame fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached Qz1d.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++replace_arrays rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:instance_ready fs stop dst).
{ apply(ready_member_kept w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(inner_union_step initial fs eu fu fu stop owns bs ts arr old' [] dst others qs rv2 M Ren eq_refl eq_refl
ltac:(unfold has_word;rewrite Aqs;exact Lsr)ltac:(unfold has_word;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)
as(h3 & a3 & G3 & T3 & Ready3 & Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->instance_segments q c n ->contained_word c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(replace_arrays rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_ & _ & _ & _ & _ & _ & _ & ReadyOld2 & _).
assert(Rrb2:instance_ready fs stop(replace_arrays rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,instance_segments(replace_arrays rb new)c n ->contained_word c n a ->memory fu a=memory fs a)
by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL & _ & BU).
pose proof(Bounds ts 72 OT)as(TL & _ & TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_ & _ & HiB);unfold contained_word in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(replace_arrays dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Cb|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Co|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q & Iq & Aq & Bq) & Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(owned_mono fu _ _ Q).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+ exists(replace_arrays dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+ exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
* apply(ready_member_kept w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
* intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite <-Arb;change(owned_terminal_table fu(table_address(replace_arrays rb new))(n2w 20*n2w 8)%w Q).
exact(owned_terminal_segment_frame fs fu stop(replace_arrays rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_ & _ & _ & _ & _ & _ & _ & _ & Grp3 & _).
rewrite <-Aqt;apply(item_values_segment_frame x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(linked_segment_frame fs fu stop(replace_arrays rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qz1a8f.

Module Qz1a90.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1a8e Qz1a8f Qz696 Qze15 Qz516.

Lemma load_word {F}(s:state 64 F) e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as <-;exists w;reflexivity.
Qed.

(* merge_tx_into_block keeps the lowered-base rows: the five unions, then the storage loop with the
   typed invariant, from the explicit seed at after_direct_unions *)
Definition storage_seed {F}(y:state 64 F) owns bs ts arr:=
forall h old others bw ow,top_state y h owns bs ts arr old others ->
gas_cell y bs 32=panSem.Word bw ->gas_cell y ts 32=panSem.Word ow ->
exists Src:word 64->Prop,(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table y bw(n2w 20*n2w 8)%w(fun v=>resident_member y h others v /\~Src v /\v<>ow) /\
item_values y ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty y r).
End Qz1a90.

Module Qz1a91.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import finite_map.
Import string.
Import mlstring.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz184e Qz9f7 Qz680.
Import Qz14fd Qz5f5 Qz184f Qz5f6.
Import Qz51 Qz52 Qz19ad.
Import Qz19ae Qz1444 Qzefa Qz66d Qz67b Qzc30 Qz6b5 Qz9ec Qz183 Qz4b Qz46 Qz6b0 Qz9fd Qz19a4 Qz1822 Qz1 Qz7e Qz8c Qz65a Qz659 Qz5f7.
Import alignment.
Import Qz19af Qz15c1 Qz15c3 Qzd6c.
Import Qz464 Qz19ad Qz19ae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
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
Import Qz65e.
Import Qz65f Qz664.
Import Qzdb Qz183.

Import Qz684 Qz654 Qz1b.
Import Qz69c Qz67b Qz66d Qz68d.
Import Qz685.
Import Qz98f Qz69b Qz991 Qz65d Qz653 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qz19af Qzc2d Qz9f7 Qz9fd Qz6b5 Qz6b0 Qz4be Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19b1 Qz1a89 Qz1a8b Qz1a8c Qz1a8d Qz1a8a.
Import Qz15d9 Qz15d6 Qz686 Qz687 Qz685 Qz68d Qz659 Qz196 Qz15d2 Qz15d1 Qz689.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1a8e Qz1a8f Qz696 Qze15 Qz516.

Import Qz1a90.

Theorem top_union_step_frame {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached Qz1d.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h pre dst post a,old=pre++dst::post /\leaf_table_slot s bs off(table_address dst) /\w2n hp<=w2n h /\
top_state t h owns bs ts arr(pre++replace_arrays dst a::post)others /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory t x=memory s x) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached Qz1d.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++replace_arrays dst a::post).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ (pre++dst::post) old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:instance_ready s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Lemma slot_unique {F}(s:state 64 F) b off v v':leaf_table_slot s b off v ->leaf_table_slot s b off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma bound_member {F}(s:state 64 F) base specs items sp:
List.Forall2(represents_block_row s base)specs items ->List.In sp specs ->exists r,List.In r items /\represents_block_row s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q & Iq & Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.

Lemma bound_rows_distinct {F}(s:state 64 F) base specs items:
List.Forall2(represents_block_row s base)specs items ->List.NoDup(map table_address items) ->
forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->
leaf_table_slot s base(record_offset sp1)a1 ->leaf_table_slot s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(bound_member s base xs rs sp2 Rest I2)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S1(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S2 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- destruct(bound_member s base xs rs sp1 Rest I1)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S2(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S1 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.

(* the storage seed for given group witnesses *)
Definition seed_facts {F}(s:state 64 F) h(old others:list table_instance)(Src:word 64->Prop) bs ts bw ow:=
gas_cell s bs 32=panSem.Word bw /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).

(* a direct union at a record offset other than 32 keeps the seed *)
Theorem seed_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached Qz1d.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->seed_facts s hp old others Src bs ts bw ow ->
evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\seed_facts t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk) Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map table_address old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(bound_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:table_address r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:table_address dst<>bw).
{ apply(bound_rows_distinct s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(bouter_row s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,instance_segments q c n ->contained_word c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>resident_member s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(ready_member_kept s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(owned_terminal_segment_frame s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(item_values_segment_frame s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.

(* the storage loop from the seed for the actual witnesses at after_direct_unions *)






Import Qz15da Qz15e6 Qz15c Qz157.

(* the registry form of the transaction outer table gives the item values htab_item reads *)
Lemma indexed_item_values {F}(s:state 64 F)hp r sources:
reusable_instance_ready s hp r ->indexed_inner_values s r sources ->
item_values s(table_address r)(registered_storage_table sources).
Proof.
intros(Base & W & Wide & Rep)Values.
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & Count & Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(order_slot(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(node_field_word(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.

(* the merge-entry seed from the transaction storage registry: the inner tables the transaction
   published (sources, registered in the ts+32 table) are group members, and the bouter values are
   ready 32-byte members outside the registry *)
End Qz1a91.

Module Qz1a92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz993 Qz1a87 Qz1a56 Qz6b5 Qzdb Qz3 Qz1 Qz994 Qz1a88 Qz171d Qz16f4 Qz17 Qzc30 Qz50 Qzefa Qzefd Qz1a52 Qzdea Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889 Qze55 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem tx_mark_mutable {F}(s t:state 64 F) bs tx msg fence first(owns:word 64->N->Prop) hp0 row name key:
runtime_tables_owning s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
List.In (record_offset row) [8;24;40;56] -> heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) ret Re Ptr Limit Me T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Theorem block_mark_mutable {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp0 ret:
runtime_tables_owning s bs tx msg fence first owns ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ apply(nodup_app_distinct old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) rv Re Ptr Lim Me T K V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.


Lemma mutable_member {F}(s:state 64 F)tx hp h off r old fresh warm owns:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s h r ->
List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(pre & q & post & Parts & (Sq & _)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp h q r (proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.

(* Re-identify the table at the current heap pointer. This avoids
   imposing heap monotonicity on the entire execution prefix. *)
Lemma mutable_append {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
mutable_cells s u tx hp ->memaddrs u=memaddrs s ->be u=be s ->
(forall off,List.In off [16;32;48;64] ->gas_cell u tx off=gas_cell s tx off) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at u stop ->mutable_cells u t tx stop ->mutable_cells s t tx hp.
Proof.
intros Past D B Slots(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(truncate_row_segments s u hp r Tr D B Keep)as Mid.
assert(Su:gas_cell u tx off=Word(table_address r))by(now rewrite Slots).
pose proof(mutable_member u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su (conj(proj1(proj1 G r Im))(proj2 Mid)) b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.

Lemma mutable_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
mutable_cells s t tx hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz1a92.

Module Qz1a93.
Import Qz1a4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz1a86 Qz1a92 Qz1a55 Qz1a87 Qz13e7 Qzd62 Qzdb Qz16f4 Qz177c Qz1a85 Qz46 Qzd57 Qz260 Qz17 Qz19b1 Qz19a2 Qz5 Qz67b Qz1599 Qz162 Qz1175 Qz4b.
Import Qzd6b Qz11fa Qz1715 Qz9fd Qzd6c Qz1714 Qzdea Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition storage_live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64) L (r:table_instance):=
(exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)).
Definition storage_live_cell {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64) L (a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists r b len,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len /\contained_word b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qzd62.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma storage_row_keep r b len a:storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem storage_live_tables:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay) Ext.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(storage_row_keep r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(storage_row_keep r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.

Definition storage_witness_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;
builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"].

(* A witness cache may grow into fresh memory. Preserve just the live
   table segments, the pre-message catalog and the four early words. *)
Theorem storage_witness_frame {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp top:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->G s ->R s ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
(forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) ->
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M (Pair & (Warm & Fields) & Early) Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+ refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia) ltac:(lia) Slab _).
* apply Names;cbn;tauto.
* intros [];apply Names;cbn;tauto.
* intros a [C|[C|[C|(r & b & len & I & S & C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+ pose proof(w2n_lt hp);split.
* split.
-- apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
* intros a E;rewrite <-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a (or_intror New)(proj1 New))].
- destruct(storage_live_tables s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al
Span D B Keep BG TG RM Ext)as((ht & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t top ht Pt(proj1 New))as E;subst ht.
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L
Rows Lay New (proj1 Span) After D B _ _ _ Et _ _).
+ intros k I;apply Names;cbn in I|-*;tauto.
+ intros a C;apply Keep;right;now left.
+ intros a C;apply Keep;right;right;right;now left.
+ intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+ intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qz1a93.

Module Qz1a94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz17bd Qz17be Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3 Qz944.
Local Opaque guest_table guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* Callee conditions inside an activation (root p entered at e): Q holds at every reached call entry. *)
Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=
forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->calls_here site0 g a0 ->Qz7e.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).


Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Entry facts of an htab_set on a live group row: the premises of set_group_live. *)


(* Stores of a callee through a local pointer miss the witness footprint. *)


(* The remaining caller conditions of get_account, at each call it reaches. *)


Theorem reader_invocation root(start:state 64 F) site f args:mapped start ->arithmetic_reader 8 f=true ->preserves_invocation root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz & Gz & Dz & Bz & _).
apply(live_transfer bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold memory_globals;rewrite Mz,Gz;reflexivity.
Qed.


(* Reflected reduction with local-pointer stores, given their placement. *)


Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;
repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.


(* Each layer: the conditions hold within its activation. *)










(* get_account: verified down to its htab_set row facts, the witness account read, and the fresh account stores. *)


End GetAccount.
End Qz1a94.

Module Qz1a95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3 Qz944.
Import Qz1a94 Qz17bd Qz17be.
Local Opaque guest_table guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* keccak256 entry: the sponge state, padding and output cells miss the witness footprint. *)


(* memcpy entry inside acct_copy: the fresh destination misses the witness footprint. *)


(* The caller conditions of the set_code writers, within one set_code activation (root p entered at e). *)


(* set_code with every writer verified: what remains is the concrete store placement, the writer entry conditions above
   (keccak cells, get_account's row facts / witness read / fresh account stores, the acct_copy target, the owner-slot jset facts),
   and destroy_account. *)


End SetCode.
End Qz1a95.

Module Qz1a96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz16db Qz460 Qz45f Qz8c Qz944.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* destroy_account = destroy_storage; set_account(addr, 1): the owner-slot jset at ts+16 is verified (jset_facts at its entry);
   destroy_storage stays an explicit invocation premise. *)


End Destroy.
End Qz1a96.

Module Qz1a97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Entry facts of a journaled delete on the storage directory: the premises of jdel_dir_live. *)






(* The caller conditions of destroy_storage within its activation (root p entered at e). *)


(* destroy_storage: the ts+24 marks (htab_set), the storage keys (sk_make) and the directory delete (jdel) are verified. *)


(* destroy_account with destroy_storage verified. *)


End DestroyStorage.
End Qz1a97.

Module Qz1a98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Local Opaque guest_table guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Entry facts of the directory delete for jdel_dir_live3. *)
Definition jdel_facts3(e:state 64 F):=exists addr,has_word e(strlit "t")address /\has_word e(strlit "key")addr /\
(forall hp outer rws,transaction_storage_directory e tx hp log kbuf outer rws ->
w2n tx+72<=w2n(table_address outer) /\ordered_journal_updates(function_body guestFn_jdel)e log).








End DestroyStorage3.
End Qz1a98.

Module Qz1a99.
Import Base.
Import words alignment.
Import panSem.
Import Qz11fa Qzd6b Qzd63 Qz9ec Qz679 Qz17c6 Qz9f7 Qz162 Qz9fd.
Open Scope N_scope.

Theorem rollback_sk_buffer_resident_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->table_bytes r<=64 ->
let a:=table_arrays_at r in
resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(table_stride r)(block_key_address bs)(table_bytes r).
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Bounds) Member Width.
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity. }
apply(allocated_region_supplies_resident_query hp r (block_key_address bs) 8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k (-> & ->) Seg;exact(proj2(proj1 Group r Member) _ _ c k Buf Seg).
Qed.
End Qz1a99.

Module Qz1a9a.
Import Base.
Import words.
Import panSem.
Import Qz177c Qz171d Qz1715 Qzd6c Qz11fa Qzd6b Qz67b Qz9fd Qz162 Qzd63 Qz9ec Qz1614 Qz1612 Qze1d Qzdb Qz183 Qz186.
Open Scope N_scope.

Theorem rollback_footprint_sk_buffer {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp & old & fresh & warm & Layout) BsBuf Log Tx Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Away:segment_apart buf 64 b len);[|unfold segment_apart in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import string.
Import mlstring.
Import Qz1a95 Qz1 Qz3.




Import finite_map.
Import panProps.
Import Ast.
Import Qz5 Qzd57 Qz1733 Qz17e Qz4b Qz17.
End Qz1a9a.

Module Qz1a9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz1a98 Qz1a99 Qz1a9a Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Local Opaque guest_table guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* The transaction table at slot 24 is a fresh row with 52-byte keys. *)


(* set_marks_live with the key at the installed storage-key buffer: the resident query is derived. *)


Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.
(* Entry facts of the marks setter htab_set(lds(ts+24), sk_make(...), 1). *)




(* The remaining caller conditions of destroy_storage: the installed sk_buf at its entry, the marks-setter arguments and the
   linked shape of the marks table, and the directory-delete facts. *)






End DestroyStorage4.
End Qz1a9b.

Module Qz1a9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz1a98 Qz1a99 Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Import Qz1a9b Qz17c1 Qz1a9a.
Local Opaque guest_table guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.


(* sk_make keeps the marks row: it writes only the installed 64-byte key buffer, outside the witness footprint. *)


(* The resident query at the installed key buffer for the ready row at the tx+24 slot. *)


(* linked_or_empty of the ready row at the tx+24 slot, from marks_row. *)


Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\marks_row x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.


(* Arguments of the marks setter htab_set(lds(ts+24), sk_make(...), 1). *)




End MarksPaths.
End Qz1a9c.

Module Qz1a9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz1a98 Qz1a99 Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Import Qz1a9b.
Import Qz1a9c Qz17c1 Qz1a9a Qze00 Qz12cf Qz2a0 Qzfb8 Qz2f5 Qz1250.
Local Opaque guest_table guestAst evaluate.


Definition gs_head_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].


Definition gs_allow:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent ep_bodyof.


Local Opaque ep_bodyof.


(* sk_make returns the installed key buffer. *)


Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\marks_row x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.




(* get_storage keeps rollback_live and the marks row; record_pre_state_read and the witness storage read remain as callee obligations. *)


End GetStorage2.
End Qz1a9d.

Module Qz1a9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz1a98 Qz1a99 Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Import Qz1a9b.
Import Qz1a9d Qz17c2 Qz1a9c Qz17c1 Qz1a9a Qze00 Qz12cf Qz2a0 Qzfb8 Qz2f5 Qz1250.
Local Opaque guest_table guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.




(* The marks htab_set keeps all linked slots. *)


Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.


End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(block_key_address bs).
Hypothesis SkHi:w2n(block_key_address bs)+64<=w2n log.




(* get_storage keeps rollback_live and the marks row; record_pre_state_read and the witness storage read remain as callee obligations. *)


End GetStorage3.
End Qz1a9e.

Module Qz1a9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177e Qz177d Qz1714 Qz67b Qz11fa Qzdea Qze1d Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17.
Import Qz177f.
Import Qz17c0 Qz1730 Qz177a Qz177c Qz1733 Qz9fd Qz11a1 Qze55 Qzefd.
Import Qz17c1.
Import Qz17c2 Qz1a9e Qz165c Qzc31 Qz67e Qzf76 Qz172b.
Local Opaque guest_table guestAst evaluate.
(* The segments of the witness footprint: four fixed regions and the segments of every live row. *)


Lemma live_row_bounds {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:
heap_ptr_at s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->instance_segments r b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:reusable_instance_ready s hp r).
{ destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(heap_fold s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _);exact(proj1(proj1 Gr' r I)).
- pose proof(heap_fold s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
(* htab_set on the witness storage cache keeps rollback_live and the linked slots, and the (possibly relocated) cache stays
   apart from every segment of the old witness footprint. *)


(* Option A: while the cache's segments lie below bs and the witness footprint lies at or above bs (the footprint floor),
   the separation premise of cache_set_live holds. *)
End Qz1a9f.

Module Qz1aa0.
Import Qzd63 Qzdfd Qzd6b Qz67b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c Qz9e5.
Import Qz1445 Qze55 Qze1d Qze58 Qz1446.
Import Qz144c Qz144b Qz1450 Qz13d7 Qz1451 Qz13d8 Qz1452 Qz1453 Qzfdf Qz65a Qz5f7 Qz654 Qz17 Qzefd Qz5f9 Qz5db Qz5d9 Qz634 Qz0 Qz1d Qz50 Qz196 Qz39b Qz63d Qz63b Qz2f0 Qz97e.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz1454 Qz890 Qzaea.
Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem storage_suffix_input_word input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qz1aa0.

Module Qz1aa1.
Import Qz1a4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qz1a45 Qz1a55 Qz1a93 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qz177c Qz9fd Qz1a9f Qz1a88 Qz436 Qz1a85 Qz46 Qz22 Qzd57 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qzc77 Qz1a3 Qz5 Qz67b Qz1d Qz13d8 Qz1aa0 Qz1454 Qz1599 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz2f5.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
storage_witness_keys=true.
Proof. vm_compute; reflexivity. Qed.
Definition storage_read_regions {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:=
((b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=journal_bytes) \/
exists r,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len) \/
(b=log /\len=w2n fence-w2n log) \/ (b=pl /\len=64) \/ (b=bo /\len=72).

Theorem storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(storage_witness_frame head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top
Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold contained_word;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs)) H (bo+n2w 64)%w ltac:(unfold system_early_catalog_cells;cbn[List.In];tauto))as B.
rewrite frame_slot_offset in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a [<-|[<-|[<-|[<-|[]]]]].
all: first [apply(W pl 64 _);[right;right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]
|apply(W bo 72 _);[right;right;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]].
- intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.

Definition storage_input_prefix (pl b:word 64) (len:N):=
b=n2w 88 /\len=w2n pl-88.

Theorem storage_witness_joint input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->
storage_cache_sites s (storage_input_prefix pl) ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
G t /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next & Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_ & _ & Sfront & _ & Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Low by lia;lia.
- pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (storage_input_prefix pl)
Decl Sys At U Pair H Limit Nib Sfront (Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists (n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End Qz1aa1.

Module Qz1aa2.
Import Base Classical.
Import words.
Import Qz1aa1 Qz9fd Qz67b.
Open Scope N_scope.

(* The location predicate is expanded to avoid depending on the dispatch
   proof that produces it. Both alternatives lie above the input prefix. *)
Lemma cache_input_gap (pl bs msg:word 64) item :
88<=w2n pl ->w2n pl<=w2n msg+176 ->
(forall c k,instance_segments item c k ->
(w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c) ->
apart_from (storage_input_prefix pl) item.
Proof.
intros Low High Loc b n c k [-> ->] In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1aa2.

Module Qz1aa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55 Qzc30.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qz1184.
Theorem block_read_mark_high {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Ready:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_high en fin hp item key (n2w 1) rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qz1aa3.

Module Qz1aa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1159 Qz1170 Qze93 Qz115f Qz9b7 Qzcfa Qzd6c Qzdea Qz1aa3 Qzf17 Qz993 Qz684 Qza12 Qz7e Qz31f Qz19d Qz2a0 Qz50 Qz6b0 Qz1 Qz4b Qz1a3 Qz44 Qz5 Qz3 Qz63 Qz17 Qz2ff.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_account_read initial s tx key.

Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:
state_frame t=state_frame s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked & Lo & Hi)|Heap].
- left;exact(conj(account_reads_frame s t tx Eq Linked)(conj Lo Hi)).
- right;exact(heap_account_read_frame phase s t tx key Eq Heap).
Qed.

Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key
Tables Linked Lo Hi Map Key Run)as(Next & Reads).
split;[exact Next|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key
Tables Heap Map Key Run)as(Next & Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.

Definition returning_witness_read_cell {F} root(start:state 64 F)a:Prop:=
forall s t value,reached root start after_block_read s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.

Theorem returning_block_lookup_high {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start block_lookup_tail s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")target ->scratchStart<=w2n a ->
returning_witness_read_cell root start a ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t target ret Visit (proj1 Ms)Key Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & K & Mark & Next & _ & AtWitness & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(block_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(state_frame before)a=memory mark a);rewrite Next;exact Keep.
Qed.

Lemma account_mark_keeps_bindings {F}(s t:state 64 F)key:
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
has_word t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & value & last & Entry & Eval & Exit & Bind).
unfold has_word;rewrite Bind;exact Addr.
Qed.

Theorem returning_optional_account_high {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->has_word s(strlit "addr")key ->
scratchStart<=w2n a ->returning_witness_read_cell root start a ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret
eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(transaction_read_mark_high s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl) Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- rewrite <-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(transaction_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm (or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(returning_block_lookup_high root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark (account_mark_keeps_bindings mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite <-FirstMark;change(memory(state_frame t)a=memory(state_frame u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qz1aa4.

Module Qz1aa5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qz4b Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qz6b5 Qz6b3 Qzd66 Qzd6c Qzf77 Qzefa Qze49 Qz9fa Qz889 Qzc30 Qz9f7.
Import Qze20 Qzf79.
Open Scope N_scope.
Import Qzf78 Qzf7a Qzf0b.

(* Arbitrary-owns companions of runtime_member_after_set / runtime_relocated_member_after_set. *)
Theorem owning_member_after_set {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp stop:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) BsR TxR MsgR Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(bounded_segment_member s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes (proj2(proj2(proj2 New))))as(Kept & W).
split;[|exact W];rewrite <-ListEq in Kept,Unique.
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.

Theorem owning_relocated_member_after_set {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp stop ns ord:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop (relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) BsR TxR MsgR Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(relocated_segment_member s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept & W).
split;[|exact W].
set(move:=relocate_member r hp ns ord).
assert(Fixed:forall l,~List.In(table_address r)(map table_address l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,relocate_member;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(table_address r)(map table_address pre++map table_address post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite (Fixed pre),(Fixed post) by(intro I;apply No;apply in_or_app;auto).
unfold move,relocate_member;destruct(classical_dec _)as[_|D];congruence. }
rewrite <-Changed,!map_app in Kept;rewrite <-ListEq in Unique.
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply relocate_member_bindings;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply relocate_member_bindings;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply relocate_member_bindings;exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[rewrite <-!map_app,map_map;change(List.NoDup(map (fun q=>table_address(move q))((old++fresh)++warm)));replace (map (fun q=>table_address(move q))((old++fresh)++warm)) with (map table_address ((old++fresh)++warm)) by(apply map_ext;intro q;symmetry;apply relocate_member_address);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End Qz1aa5.

Module Qz1aa6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qz4b Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qz6b5 Qz6b3 Qzd66 Qzd6c Qzf77 Qzefa Qze49 Qz9fa Qz889 Qzc30 Qz9f7.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qzf76 Qz562 Qz66e.
Import Qzf80.
Import Qzefd Qz1164 Qz1168 Qz1163.
Open Scope N_scope.
Import Qz1169 Qz1aa5 Qzf0b.

(* Arbitrary-owns mirror of runtime_read_set_result_with_post. *)
Theorem owning_read_set_result_with_post {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) o row r hp key value ret (post:word 64->table_instance->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
( (truncate_row t hp r /\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same & SamePost)|(ns & ord & stop2 & Hp2 & _ & Grown & Post)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop (proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(owning_member_after_set s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(owning_relocated_member_after_set s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End Qz1aa6.

Module Qz1aa7.
Import Qz994.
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
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzd64 Qzd65.
Import Qzd75 Qz6b3.
Import Qzd82.

Import Qzdfa.
Import Qzd77.
Import Qzdfb.
Import Qzf0d Qzefc Qzf16 Qz843 Qze5.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qzf81 Qze1d Qzd6b.
Import Qze55 Qz1153 Qz1154.
Import Qz1155.
Import Qz1157.
Import asm.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzf4f Qzf50 Qzf1e Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz461.
Import Qz4b Qze1e Qze48 Qzf73 Qzded Qze55 Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qz6b5 Qz6b3 Qzd66 Qzf77 Qzefa Qze49 Qz9fa Qz889 Qzc30 Qz9f7.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qz562 Qz66e.
Import Qzf80.
Import Qz116f.
Import Qzefd Qz1164 Qz1168.
Import Qze90 Qzd6b.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Import Qz116a Qz1163 Qz1162 Qze14.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0b Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz6b5 Qz16e9 Qz46 Qz183 Qzdb Qzd6c Qz9fd Qz9f7 Qz6b0 Qz67b Qz162 Qz4b Qz680 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qz1169 Qze1d.
Open Scope N_scope.
Import Qz1170 Qz116f Qz1159 Qz1153 Qz1195 Qz116a Qz1169 Qzf81 Qzf17 Qz1a51 Qz1aa5 Qz1aa6.

(* Arbitrary-owns mirrors of the account read-mark chain. *)

Lemma owning_state_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros E G;apply(runtime_tables_heap_frame s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.


Theorem owning_read_set_result {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret (post:word 64->table_instance->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(owning_read_set_result_with_post s t bs tx msg fence first owns
o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.

Theorem owning_heap_read_set {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence firstmsg(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
heap_read_key first s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
after_read_key first t stop target key /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence firstmsg owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(owning_read_set_result s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret (fun stop target=>after_read_key first t stop target key) Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After & Align & Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+ exact(relative_set_first_read s t hp r key (Word value) ret R H Al Limit Rel M T K V Run).
+ assert(Cases:truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh & Q)].
- exact(public_set_relative_key s t hp r key (Word value)ret R H Al Limit Pos M T K V Run).
- exact(public_set_resident_frontier s t hp r key (Word value)ret (proj1 R) Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns & ord & stop & Hp & Ast & Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.

Theorem owning_supported_set {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Layout & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(public_set_supported_key s t hp r key (Word value) ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(owning_member_after_set s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(owning_relocated_member_after_set s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.

Theorem owning_linked_transaction_read_mark {F}(s t:state 64 F) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) row name key item hp:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
destruct(owning_supported_set en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key (n2w 1)ret
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Rel Me T Key V Body)
as(stop & target & Hp & Span & Addr & Size & Done & Tables' & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem owning_heap_transaction_read_mark {F}(initial:bool)(s t:state 64 F) bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) row name key item hp:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
heap_read_key initial s hp item key ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\after_read_key initial t stop target key /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:heap_read_key initial en hp item key)by(destruct initial;[exact Rel|exact(repeat_read_frame s en _ _ _ Entry Rel)]).
destruct(owning_heap_read_set initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key (n2w 1)ret
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Post & Addr & Size & Done & Tables' & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(repeat_read_frame fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem owning_high_account_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->linked_account_reads s tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\linked_account_reads t tx.
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width) High Fit M Key Run.
destruct(owning_linked_transaction_read_mark s t bs pl rows n bo arr tx log builder msg fence first owns (Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR (or_introl eq_refl) Slot H Row
ltac:(right;rewrite Width;auto) M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem owning_heap_account_read_mark {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->heap_account_read initial s tx key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(if initial then heap_account_read false t tx key else linked_account_reads t tx).
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width & Pos) M Key Run.
destruct(owning_heap_transaction_read_mark initial s t bs pl rows n bo arr tx log builder msg fence first owns (Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR (or_introl eq_refl) Slot H Row
Pos M Key Run)as(Rt & (stop & target & Hp & Span & Post & Addr & Sz & Done) & Keep).
split;[exact Rt|].
assert(SlotT:leaf_table_slot t tx 8(table_address target)).
{
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.

Theorem owning_account_mark_step {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) key:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR [(A & Hi & Fit)|H] M Key Run.
- destruct(owning_high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(owning_heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Qz1aa7.

Module Qz1aa8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz993 Qz2a0 Qz9b7 Qz3 Qz1 Qz116d Qz116e Qz1158 Qz17 Qz1aa4 Qze93 Qz2ff Qzf17 Qzcfa Qz7e Qz50 Qzd6c Qz5 Qz6b0 Qz116c Qz4b.

Open Scope N_scope.

Definition account_block_key {F}(s:state 64 F)bs key:Prop:=
(linked_block_index s bs /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_block_read s bs key.

Local Lemma account_block_key_frame {F}(s t:state 64 F)bs key:
state_frame t=state_frame s ->account_block_key s bs key ->account_block_key t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(block_index_frame s t bs Frame Linked)(conj Lo Hi)).
- right;exact(heap_block_read_frame s t bs key Frame Heap).
Qed.

Local Lemma account_mark_keeps_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->account_block_key t bs key.
Proof.
intros Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked (or_introl eq_refl)Map Key Run).
- right.
exact(transaction_read_keeps_heap_block s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap (or_introl eq_refl)Map Key Run).
Qed.

Definition returning_witness_tables {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=
forall en t value,reached root start after_block_read en ->R en ->
evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.

Theorem returning_block_lookup_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Witness before done_ ret AtWitness Tb Read)).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem returning_optional_account_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
exact(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(returning_block_lookup_tables root start marked last key value bs pl rows n bo arr tx log
builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
Qed.
End Qz1aa8.

Module Qz1aa9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz185f Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz1176 Qz17 Qz2ff Qz60 Qzf17 Qz50 Qz51 Qz7e Qzc2c Qza12 Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qzae9 Qz1d Qz162 Qzde9 Qz4b Qz1a2.

Open Scope N_scope.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returning_account_frame input ctxt initial k root scope s t ret (R:state 64 HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n sponge_frontier<=w2n hp<=w2n heap_limit) ->
(forall u v hp next,R u ->table_heap_frame u v hp next ->R v) ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s (set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached root scope empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp & Ptr & Align & Low & High).
destruct(returning_empty_account_heap_frame start b u hp Map (Qz437.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next & Alloc & _).
exact(Transfer b u hp next Tb Alloc).
Qed.




Theorem returning_account_keeps_indexed_tables input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->w2n sponge_frontier<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(returning_account_frame input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(indexed_transfer_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals HostMemory)Frame)(f_equal (@memaddrs 64 HostMemory)Frame)(f_equal (@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next (Tables & Indexes & Floor & Links).
exact(indexed_table_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.

Import Qz67b.

Theorem returning_account_keeps_indexed_tables_and_message input ctxt initial k root scope s t ret
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
R s ->w2n sponge_frontier<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->
R last /\forall a,contained_word msg 176 a ->memory last a=memory en a) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u /\forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame input ctxt initial k root scope s t ret P D Root Visit
(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame (Ready & Old);split.
+ exact(indexed_transfer_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals HostMemory)Frame)(f_equal (@memaddrs 64 HostMemory)Frame)
(f_equal (@be 64 HostMemory)Frame)Ready).
+ intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u (Ready & Old).
destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next ((Tables & Indexes & Floor & Links) & Old)Frame;split.
+ exact(indexed_table_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+ intros a Own.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & _ & _ & Msg & First & _).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Fit:w2n a+8<=w2n hp)by(unfold contained_word in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At (Ready & Old)Read.
destruct(Optional en last v At Ready Read)as(Next & Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End Qz1aa9.

Module Qz1aaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 ProtectedGlobal Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz9fd Qzd68 Qz4ab Qzd8a.
Import Qz6b5 Qz6b3 Qzd66 Qzd6c Qzf77 Qzefa Qze49 Qz9fa Qz889 Qzc30 Qz9f7.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qzf76 Qz66e.
Import Qzf80.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1.
Import Qz9c3 Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf73 Qz161.
Import Qze51 Qzdea.
Import Qz9f7 Qzf80.
Import Qze55 Qz1153 Qz1154.
Import Qz1155.
Import Qz1157.

Import Qz993 Qzd6b Qz6b5 Qzdb Qz3 Qz1 Qz46 Qz183 Qz17 Qz63 Qzf17 Qz50 Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz4b.
Import Qz994 Qz116d Qzded Qz116a Qzf81.
Import panSem.
Import Qz993 Qz2a0 Qz9b7 Qz116d Qz116e Qz1158 Qz1aa4 Qze93 Qz2ff Qzf17 Qzcfa Qz50 Qzd6c Qz6b0 Qz116c.
Import Qz994.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzded Qzd66.

Import Qzd77.
Import Qzdfb.
Import Qzf0d Qz843.
Import Qz116f.
Import Qzefd Qz1164 Qz1168.
Import Qze90 Qzd6b.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Import Qz116a Qz1163 Qz1162 Qze14.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0b Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz6b5 Qz16e9 Qz46 Qz183 Qzdb Qzd6c Qz9fd Qz9f7 Qz6b0 Qz67b Qz162 Qz4b Qz680 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1159 Qz1153 Qz1195 Qz116a Qz1169 Qzf81 Qzf17 Qz1a51 Qz1aa5 Qz1aa6.
Open Scope N_scope.
Import Qz1aa7 Qzf81 Qz1158 Qz116e Qz1aa8 Qz116c Qzf17.

(* Arbitrary-owns mirrors of the block-read marks and the optional account body (witness kept as a premise). *)
Theorem owning_relative_set {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) o row r hp key value ret:
runtime_tables_owning s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_tables_owning t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit (or_introl Rel) M T K V Run).
Qed.

Theorem owning_high_block_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) key ret:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->linked_block_index s bs ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\linked_block_index t bs.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size) High Fit M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(owning_supported_set en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields account_index_table item hp key (n2w 1)rv
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit ltac:(right;rewrite Size;auto) Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply owning_state_frame;[exact Exit|exact Rt]|].
apply(block_index_frame fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep bs 80 _ BsR).
- change(memory(state_frame en)(bs+n2w 72)%w=Word(table_address item));rewrite Entry;exact Slot.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem owning_heap_block_read_mark {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop) key ret:
let R:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->heap_block_read s bs key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size & Pos) M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(owning_relative_set en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields account_index_table item hp key (n2w 1)rv
(owning_state_frame s en _ _ _ _ _ _ Entry Tables) BsR TxR MsgR Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
eapply owning_state_frame;[exact Exit|exact Rt].
Qed.

Lemma account_block_key_frame_k {F}(s t:state 64 F)bs key:
state_frame t=state_frame s ->account_block_key s bs key ->account_block_key t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(block_index_frame s t bs Frame Linked)(conj Lo Hi)).
- right;exact(heap_block_read_frame s t bs key Frame Heap).
Qed.

Lemma mark_keeps_block_key_k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->account_block_key t bs key.
Proof.
intros Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked (or_introl eq_refl)Map Key Run).
- right.
exact(transaction_read_keeps_heap_block s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap (or_introl eq_refl)Map Key Run).
Qed.

(* The block lookup tail keeps both the message tables and an arbitrary-owns table predicate, given the witness keeps both. *)
Theorem dual_block_lookup_tables {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd & WdO).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).
(* get_account_optional keeps both table predicates (the witness read kept as a premise). *)
Theorem dual_optional_account_tables {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(owning_state_frame u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(dual_block_lookup_tables root start marked last key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(owning_state_frame last t _ _ _ _ _ _ Exit Lo)).
Qed.
End Qz1aaa.

Module Qz1aab.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz185f Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz1176 Qz17 Qz2ff Qz60 Qzf17 Qz50 Qz51 Qz7e Qzc2c Qza12 Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qzae9 Qz1d Qz162 Qzde9 Qz4b Qz1a2.
Import Qz67b.
Import asm.
Import Qzc Qz10 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz2c8 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz249 Qz321 Qzdf2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz2f0.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 ProtectedGlobal.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.

Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzd68 Qz4ab Qzd8a.
Import Qz6b3 Qzf77 Qzefa Qze49 Qz9fa Qzc30.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qzf76 Qz66e.

Import Qz7e Qz1d Qz6af Qz681 Qz52c.
Import Qz655 Qz5c5 Qz525 Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz163 Qz5c7.
Import Qz67d Qz66d Qz2f5 Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1.
Import Qz9c3 Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf73 Qz161.
Import Qze51 Qzdea.
Import Qz9f7 Qzf80.
Import Qze55 Qz1153 Qz1154.
Import Qz1155.
Import Qz1157.

Import Qz993 Qzd6b Qz6b5 Qzdb Qz3 Qz1 Qz46 Qz183 Qz17 Qz63 Qzf17 Qz50 Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz4b.
Import Qz994 Qz116d Qzded Qz116a Qzf81.
Import panSem.
Import Qz2a0 Qz3 Qz1 Qz17 Qz1aa4 Qz2ff Qz7e Qz50 Qz5 Qz6b0 Qz4b.
Import Qz994.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzded Qzd66.

Import Qzdfb.
Import Qzf0d Qz843.
Import Qz116f.
Import Qzefd Qz1164 Qz1168.
Import Qze90 Qzd6b.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Import Qz116a Qz1163 Qz1162 Qze14.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0b Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz6b5 Qz16e9 Qz46 Qz183 Qzdb Qzd6c Qz9fd Qz9f7 Qz6b0 Qz67b Qz162 Qz4b Qz680 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1159 Qz1153 Qz1195 Qz116a Qz1169 Qz1a51 Qz1aa5 Qz1aa6.
Import Qz1aa7 Qzf81 Qz1158 Qz116e Qz1aa8 Qz116c Qzf17.
Open Scope N_scope.
Import Qzdea Qzde9 Qz1aa9 Qz1aaa Qz1aa7.

Lemma owning_message_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp stop:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.
Lemma owning_heap_frame {F}(s t:state 64 F)bs tx msg fence first owns hp stop:
runtime_tables_owning s bs tx msg fence first owns ->table_heap_frame s t hp stop ->runtime_tables_owning t bs tx msg fence first owns.
Proof. intros G [H E A Span B T D By W];exact(owning_message_frame s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.

(* get_account keeps the message tables and an arbitrary-owns table predicate, given the key facts at the optional body and the witness. *)
End Qz1aab.

Module Qz1aac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55 Qzc30.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qz1184.
Import Qzefd Qzd6b.
Theorem block_read_mark_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) rv Re Ptr Lim Me T K V Body b len a Low Size End (proj1(apart_as_segments _ _)Apart b len Own)Cell).
Qed.
End Qz1aac.

Module Qz1aad.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd6b Qz6b5 Qz6b3 Qzd63 Qzdea Qzd6c Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qz4b.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9b7 Qz319 Qz2f5 Qz437 Qz436 Qz22 Qz1ad Qz31c Qz1182 Qz43d Qz17 Qz9e3 Qz60f Qz19d Qz31f Qz7e Qzc77 Qz1171 Qzd6c Qz5 Qz1181 Qz1d Qz162 Qzd75 Qzde6 Qzd0d Qz4b Qzd19.
Import Qz67b.
Import words.
Import panLang.
Import SourceSemantics.
Import Qzcec Qz9b7 Qz3 Qz2f5 Qz46b Qz99a Qzd18 Qz99b Qz9e3 Qz942 Qz19d Qz7e Qz890 Qz5 Qz1d Qzc97 Qzaea.
Import Qz186e.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Ast HostMemory.
Import Qz185f Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz1176 Qz17 Qz2ff Qz60 Qzf17 Qz50 Qz51 Qz7e Qzc2c Qza12 Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qzae9 Qz1d Qz162 Qzde9 Qz4b Qz1a2.
Import asm.
Import Qzc Qz10 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qzda Qz152 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz2c8 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz249 Qz321 Qzdf2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz1a3 Qz5f Qzd91 Qz153 Qz22 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz2f0.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzf4f Qzf50 Qzf1e Qzdc8 Qzf52 ProtectedGlobal.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.

Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz461.
Import Qze1e Qze48 Qzd68 Qz4ab Qzd8a.
Import Qzf77 Qzefa Qze49 Qz9fa Qzc30.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13.

Import Qz1d Qz6af Qz681 Qz52c.
Import Qz655 Qz5c5 Qz525 Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz3a7 Qz163 Qz5c7.
Import Qz67d Qz2f5 Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz9b8 Qz4d1.
Import Qz9c3 Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qze6f.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf73 Qz161.
Import Qze51.
Import Qzf80.
Import Qze55 Qz1153 Qz1154.



Import Qz6b5 Qzdb Qz46 Qz183 Qz63 Qz9fd Qz162 Qz889 Qze1d.
Import Qzf81.
Import Qz2a0 Qz3 Qz1 Qz17 Qz1aa4 Qz2ff Qz7e Qz50 Qz5 Qz6b0 Qz4b.
Import Qz994.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzded Qzd66.

Import Qzdfb.
Import Qzf0d Qz843.
Import Qz116f.
Import Qzefd Qz1164 Qz1168.
Import Qze90 Qzd6b.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Import Qz116a Qz1163 Qz1162 Qze14.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0b Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz6b5 Qz16e9 Qz46 Qz183 Qzdb Qzd6c Qz9fd Qz9f7 Qz6b0 Qz67b Qz162 Qz4b Qz680 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1159 Qz1153 Qz1195 Qz116a Qz1169 Qz1a51 Qz1aa5 Qz1aa6.
Import Qzf81 Qz1158 Qz116e Qz1aa8 Qz116c Qzf17.
Import Qzdea Qzde9 Qz1aa9 Qz1aaa Qz1aa7.
Import extra.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0.
Import Qz5c6 Qz5c5 Qz562.
Import Qz656 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qzc17 Qz5ea.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Import Qzcea Qz890 Qz9e3 Qzceb Qzaea.
Open Scope N_scope.
Import Qz946.
Import Qz1171 Qz1183 Qz186f Qzcec Qz1aab Qz1aaa.

Lemma owning_block_heap_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp stop:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as((Base & Width & Wide & Rep) & Sep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB & Size & Limit).
specialize(Sep _ _ b len P88 Seg);unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.

(* The witness read inside a get_account run keeps both table predicates (time-cut via the enclosing run). *)
Lemma witness_dual input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(owning_block_heap_frame en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End Qz1aad.

Module Qz1aae.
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
Import Qz6c5 Qz63b Qz13b9 Qz162 Qz60f Qzd17 Qzd10 Qz975 Qz4b.
Local Opaque guestAst guest_table evaluate.
Theorem witness_high_cell input ctxt s0 k en st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->reached dispatch_body en after_block_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+ refine(dispatch_hash_invocation_frame start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start st u base lower M Base U Saved (reached_trans _ _ _ _ _ _ Root Sub) Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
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
End Qz1aae.

Module Qz1aaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzefd Qzf81 Qzf78 Qze55 Qzc30.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qz1184.
Import Qzf76.
Theorem block_read_mark_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k setter_layout_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,heap_ptr_at t stop /\w2n stop<=w2n heap_limit.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(setter_layout_globals en fin hp rv Me Ptr Al Lim Body)as(Gl & stop & Hp & _ & _ & Fit).
split.
- intros k In;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals(state_frame s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End Qz1aaf.

Module Qz1ab0.
Import Qzdfc Qze90 Qzd6b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qz1183 Qzd6c Qz1158 Qz1157 Qz1155 Qzf17.
Import Qz1159 Qz115a Qz1185 Qz1188.
Import Qz1aae Qz1aa3 Qz1aaf Qzf76.
Local Opaque guestAst guest_table evaluate.
Import Qz13bb.
Theorem reached_initialized_block_lookup_high_cell {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->
runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first ->has_word st(strlit "addr")target ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Key Run)
as[Eq|(m & fin & before & done_ & v & AtMark & Entry & K & Mark & Next & _ & AtW & Read & Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(runtime_msg_state_frame st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(state_frame m));rewrite Entry;exact Ms).
pose proof(block_read_mark_high m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(block_read_mark_layout m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl & h & H & Fit).
assert(Hb:heap_ptr_at before h)by(change(heap_ptr_at(state_frame before)h);rewrite Next;exact H).
assert(G:forall k,List.In k setter_layout_keys ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner & nib & B & Nib & Nlo).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & F0 & F1 & First & BG & _).
rewrite(G (strlit "bs") (or_introl eq_refl)),BG in B;injection B as <-.
pose proof(reached_return_time _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]).
pose proof(reached_witness_high_cell input ctxt s0 k before done_ rv nib addr h sp lower D (reached_trans _ _ _ _ _ _ Root AtW) Floor Hb Fit S Cap U P ltac:(lia) Nib ltac:(change(w2n heap_limit)with scratchStart in Lim;lia) Read)as W.
change(memory(state_frame last)addr=memory(state_frame st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(state_frame before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qz1ab0.

Module Qz1ab1.
Import Qzdfc Qze90 Qzd6b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Local Opaque guestAst guest_table evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/heap_account_read initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:state_frame t=state_frame s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A & Hi & Fit)|H];[left;exact(conj(account_reads_frame s t tx E A)(conj Hi Fit))|right;exact(heap_account_read_frame phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(A & Hi & Fit)|H] M Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import Qz13bb Qz1ab0.
Theorem reached_optional_account_high_cell {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en (after_account_mark(function_body guestFn_get_account_optional))after ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Sys) Active) After)as Ma.
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_key_phase_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_initialized_block_lookup_high_cell input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz1ab1.

Module Qz1ab2.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import alignment.
Import Qz538 Qz547 Qz54d Qz553 Qz54c Qz560.
Import Qz561 Qz545 Qz91 Qzd2 Qz14f Qz184 Qz518.
Import Qz16e7 Qz16e6.
Lemma apart_unused_leaf {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Dist & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & NodeRoom & _).
assert (Small:cap+2<dimword 64)by lia.
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:apart_insertion_layout pre tab keys nodes order pos size stride cap).
{ unfold apart_insertion_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(apart_constructed_leaf pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ix ltac:(lia) LayoutP Tail a Above Out Entry CountDist).
Qed.
End Qz1ab2.

Module Qz1ab3.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz39b Qz4d0.
Definition first_table_writes (tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=>
(w2n keys+w2n idx*stride<w2n a+8 /\w2n a<w2n keys+w2n idx*stride+size) \/internal_cells nodes idx a \/a=order_slot order pos \/
exists i,List.In i [24;56;64] /\a=(tab+n2w i)%w.
Lemma first_insert_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(shaped_one val Shape)as(w & ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(apart_unused_leaf entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+ destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+ intro X;apply Apart;right;now left.
+ intro X;apply Apart;right;right;now left.
+ intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+ intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem empty_setter_apart {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> writes_within(first_table_writes tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_apart st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qz1ab3.

Module Qz1ab4.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Definition scratch_table_order (tab keys nodes ord parent:word 64) stride cap:=
scratchStart<=w2n ord /\ w2n ord+(cap+1)*8<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n keys /\
w2n keys+(cap+1)*stride<=w2n tab /\w2n tab+88<=w2n parent.
Lemma reverse_array_separation tab keys nodes ord parent stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->
distinct_leaf_arrays tab nodes ord cap /\segment_apart tab 88 keys ((cap+1)*stride).
Proof. intros(_ & O & N & K & H);pose proof(w2n_lt parent);unfold distinct_leaf_arrays,segment_apart;repeat split;lia. Qed.
Lemma scratch_set_writes_inside tab keys nodes ord parent idx pos size stride cap:
scratch_table_order tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->
forall a,first_table_writes tab keys nodes ord idx pos size stride a ->
scratchStart<w2n a+8 /\w2n a<w2n parent.
Proof.
intros(Low & O & N & K & H) I J Len a [Copy|[Node|[->|(i & In & ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i & In & ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(bounded_node_field _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite order_slot_offset,frame_slot_offset by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem scratch_first_union_frame {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
scratch_table_order tab keys nodes ord parent 24 cap ->
root_known_empty s tab ->node_header s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->
leaf_table_slot s tab 0(n2w 20) ->leaf_table_slot s tab 8(n2w 24) ->leaf_table_slot s tab 32 keys ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 ord ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(first_table_writes tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia) ltac:(lia) a W);destruct(Band a Read);lia.
- apply(empty_setter_apart s t tab idx 20 24 keys nodes ord pos cap (panSem.Word value) ret M T V Root Head I J);[|exact Run].
destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & K & _).
unfold apart_insertion_layout;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qz1ab4.

Module Qz1ab5.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz39b Qz4d0.
Import Qz16e6 Qz16e8 Qz15a Qz580.
Definition apart_singleton {F}(s:state 64 F) tab idx size stride keys nodes order pos cap:=
apart_insertion_layout s tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride /\gas_cell s tab 56=panSem.Word idx /\
valid_field s nodes idx 24 (n2w size*n2w 8)%w /\ memory s(order_slot order pos)=panSem.Word idx.
Lemma first_insert_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_apart_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag & Ord & -> & Gl & Hd & Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put)as(_ & New & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot z tab off w ->leaf_table_slot post tab off w).
{ intros off w B D [Valid Old];split;[rewrite Dom;exact Valid|unfold gas_cell;rewrite Else;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(apart_singleton post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(distinct_leaf_addresses tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH & OH & _).
split;[unfold apart_insertion_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link & In);split;[unfold node_link;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem empty_setter_apart_singleton {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> apart_singleton t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_apart_singleton st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qz1ab5.

Module Qz1ab6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15e Qz527 Qz544 Qz160 Qz157 Qz15c Qzdb Qz46 Qz162 Qz17 Qz1 Qz39b Qz5 Qz3 Qz183 Qz16e7 Qz1ab2 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Placement-generic footprint of the table writers on a table whose header [tab,tab+88) and arrays (keys, nodes,
   order) are arbitrary address ranges: a protected word apart from all four segments is kept. *)
Definition seg_apart(a base:word 64) len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition table_apart(a tab keys nodes order:word 64) stride cap:=
seg_apart a tab 88 /\seg_apart a keys((cap+1)*stride) /\seg_apart a nodes((cap+1)*32) /\seg_apart a order((cap+1)*8).
Definition table_room(tab keys nodes order:word 64) stride cap:=
w2n tab+88<=dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64.
Lemma header_word_apart(a tab:word 64) off:off+8<=88 ->w2n tab+88<=dimword 64 ->seg_apart a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold seg_apart in S;rewrite frame_slot_offset in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64) cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->
w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold node_field_word,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64) cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma node_cell_apart(a nodes i:word 64) cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->a<>node_field_word nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold seg_apart in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma internal_cells_apart(a nodes i:word 64) cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->
seg_apart a nodes((cap+1)*32) ->~internal_cells nodes i a.
Proof. intros I R S(k & In & E);apply(node_cell_apart a nodes i cap k I ltac:(cbn in In;lia) R S E). Qed.
Lemma order_slot_apart(a order pos:word 64) cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->
seg_apart a order((cap+1)*8) ->a<>order_slot order pos.
Proof. intros I R S E;subst a;unfold seg_apart in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.

(* htab_new_node with an empty free list writes only the next counter. *)


(* htab_new_internal with an empty free list: the next counter and the four cells of the new node. *)



(* htab_new_leaf with an empty free list: the key slot, the new node, the order slot, the leaf count and next. *)
Lemma new_leaf_apart {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64) size stride cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
table_room tab keys nodes order stride cap ->table_apart a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R & Rk & Rn & Ro)(S & Sk & Sn & So).
pose proof Layout as(_ & _ & _ & Width & _).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(apart_unused_leaf s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold seg_apart in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(internal_cells_apart a nodes next cap Ix Rn Sn).
- exact(order_slot_apart a order pos cap ltac:(lia) Ro So).
- exact(header_word_apart a tab 24 ltac:(lia) R S).
- exact(header_word_apart a tab 64 ltac:(lia) R S).
Qed.
End Qz1ab6.

Module Qz1ab7.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1ab4 Qz529 Qz548 Qz527 Qz16e8 Qz1ab5.
Definition outside_deletion (parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma scratch_write_excluded tab keys nodes ord parent idx pos a:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->outside_deletion parent a ->
~first_table_writes tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(scratch_set_writes_inside tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia) a W);unfold outside_deletion in Outside;lia. Qed.
Lemma scratch_relink_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O Eq;apply(scratch_write_excluded _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(scratch_write_excluded _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
End Qz1ab7.

Module Qz1ab8.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1ab4 Qz529 Qz548 Qz527 Qz16e8 Qz1ab5.
Import Qz1ab7 Qz51c.
Theorem scratch_internal_split_frame {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:
scratch_table_order tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
unused_node_header s tab ni(n2w 4) ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni (n2w 4) bit id Code eq_refl eq_refl Head BI Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~internal_cells nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & _).
apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_relink_frame pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try exact Outside;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(scratch_write_excluded _ _ _ _ _ ni ni a Layout BI BI Outside).
+ right;right;right;exists 64;split;[cbn;auto|exact Bad].
+ right;now left.
Qed.
End Qz1ab8.

Module Qz1ab9.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1ab4 Qz529 Qz548 Qz527 Qz16e8 Qz1ab5.
Import Qz1ab7 Qz1ab8.
Theorem scratch_allocation_pair_frame {F}(s t:state 64 F) tab keys nodes ord parent bit value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")(n2w 1) ->has_word s(strlit "p")(n2w 0) ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region (Lay & Head & Root & Tag & Ord) M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(apart_insertion_layout s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(node_header s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(in_capacity_apart_leaf_layout entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Alloc:unused_node_header pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(scratch_internal_split_frame pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try (change(3<=4);lia);try (change(2<=4);lia);try (change(1<=4);lia);try (change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(scratch_write_excluded _ _ _ _ _ (n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia) Outside)as Out.
apply(apart_unused_leaf entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+ destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+ intro Hit;apply Out;right;now left.
+ intro Hit;apply Out;right;right;now left.
+ intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+ intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Qz1ab9.

Module Qz1aba.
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
Import Qz2ae Qz7f Qz4c Qz4d Qzdb Qz64 Qz3c Qz15d.
Definition scratch_cursors {F}(s:state 64 F)(fp sp:word 64):=
FLOOKUP(globals s)frame_key=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition tracks_count {F} (need:bool) names p:=forall(s t:state 64 F) tab fp sp ret,
code s=guest_table ->scratch_cursors s fp sp ->has_word s(strlit "t")tab ->scalar_bindings names s ->
(need=true ->gas_cell s tab 24=panSem.Word(n2w 0)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 24=panSem.Word(n2w 0).
Lemma count_other {F} need names off e p:off<>n2w 24 ->scalar_field names e=true ->
@tracks_count F need names p -> @tracks_count F need names (Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(scalar_value _ _ _ Sc V)as(v & E).
destruct(single_store_tail _ _ _ _ _ _ _ _ (increment_eval _ _ _ _ T) E Run)as(u' & L & G & O & R').
(* The code mapping is invariant over the entire return and its suffix. *)
assert(Cu:code u'=guest_table)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold gas_cell;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma count_store {F} names p:@tracks_count F true names p ->
@tracks_count F false names (Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R).
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ T) eq_refl Put)as(_ & New & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
apply(Tail u t tab fp sp ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C));try exact R.
- unfold scratch_cursors in *;rewrite G;exact A.
- unfold has_word;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma count_alloc {F} need names k e p:k<>strlit "t" ->word_arg e=true ->
@tracks_count F need (k::names)p ->@tracks_count F need names (DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C (Fp & Sp & Ord) T V Z Run.
destruct(scratch_scope _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u & last & ptr & bytes & _ & L & Mem & Cu & Gu & Low & _ & Mt & _ & R).
unfold gas_cell;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold scratch_cursors;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence || exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold gas_cell;rewrite Mem;apply Z,H.
Qed.
Lemma count_ret {F} names:@tracks_count F true names (panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite T in Run;destruct (_<=?_) in Run;[injection Run as <- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem scratch_fields_zero_count {F}:@tracks_count F false table_names table_fields.
Proof.
repeat first [apply count_store|apply count_other;[vm_compute;discriminate|reflexivity|]
|apply count_alloc;[discriminate|reflexivity|]|apply count_ret].
Qed.
End Qz1aba.

Module Qz1abb.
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
Definition deletion_header_words (keys nodes ord:word 64):list (N*word 64):=
[(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
has_word s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->gas_cell u tab i=if N.eq_dec i off then panSem.Word val else gas_cell s tab i.
Proof.
intros T V E i Small Off;destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ T) V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold has_word in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(return_after_store _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local) ltac:(resolve_local) put)as effect end;
destruct(store_keeps_bindings _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put) previous_code)as new_code.
End Qz1abb.

Module Qz1abc.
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
Import Qz1ab4 Qz1abb Qz17c Qz183 Qz63 Qz17 Qz46 Qz4d Qz157.
Definition fresh_scratch_deletion {F}(s:state 64 F)tab parent:=
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell s tab i=panSem.Word w.
End Qz1abc.

Module Qz1abd.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1abc Qz1abb Qz1ab4 Qz559 Qz2e4 Qze5.
Import alignment.
Lemma returned_set_table_aligned {F}(s t:state 64 F) tab ret:
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & _).
change(eval s (panLang.Load One (increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(increment_eval s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply mapped_word_aligned;rewrite <-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem fresh_deletion_union_set {F}(s t:state 64 F)parent tab key value ret P:
mapped s ->frame_record parent ->fresh_scratch_deletion s tab parent ->has_word s(strlit "t")tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,disjoint_cells P W /\writes_within W (memory s)(memory t).
Proof.
intros M Fr (keys & nodes & ord & Layout & Cells) T K V Run Band.
assert(Ftab:frame_record tab).
{ pose proof(returned_set_table_aligned s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab i w).
{ intros i w Small Div In;exact(conj(scalar_frame_access s tab i M Ftab ltac:(lia) Div)(Cells i w In)). }
apply(scratch_first_union_frame s t tab keys nodes ord parent (n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Qz1abd.

Module Qz1abe.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.
Import Parameters.
Import Qz1ab9 Qz1ab4 Qz1ab7 Qz1ab5 Qz16e7 Qz1abd Qz559 Qz2e4.
Lemma scratch_singleton_root {F}(s:state 64 F)tab keys nodes ord parent:
mapped s ->frame_record parent ->scratch_table_order tab keys nodes ord parent 24 4 ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->leaf_table_slot s tab 56(n2w 1).
Proof.
intros M Fr Region (( _ & _ & _ & _ & _ & _ & Len & _) & _ & Root & _).
split;[|exact Root].
assert(Ftab:frame_record tab).
{ destruct Fr as(_ & Roof & _);destruct Region as(Lo & A & B & C & End);split;[lia|split;[lia|]].
apply mapped_word_aligned;rewrite <-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(scalar_frame_access s tab 56 M Ftab ltac:(lia) eq_refl).
Qed.
Theorem scratch_split_setup {F}(s t:state 64 F)tab keys nodes ord parent d value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
w2n d<160 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _ & _ & Tag & _).
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
destruct(terminal_setup_call s t insertion_allocations nodes (n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia)
(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ T (proj1 Root)(proj2 Root)) Run)
as (u & fin & N & P & Frame & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Frame;exact M).
assert(Su:apart_singleton u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite <-End,<-Frame.
apply(scratch_allocation_pair_frame u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold has_word;match goal with |- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));assumption end.
Qed.
End Qz1abe.

Module Qz1abf.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.
Import Qz5a3 Qz5a0 Qz5a4 Qz189 Qz176.
Import Qz1abe Qz1ab7 Qz1ab4 Qz1ab5 Qz16e7 Qz59b.
Theorem scratch_singleton_comparison {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w 20) ->has_word s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall x,outside_deletion parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(compared_access_path s t a b 20 ret M B A Len (or_introl eq_refl) Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Small & New & Frame)].
all:change(memory(state_frame t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(update_existing_footprint pre fin nodes(n2w 1)value ret (header_read_at _ _ _ _ Tp (proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact Leaf]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)).
intro Eq;apply(scratch_write_excluded _ _ _ _ _ (n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia) ltac:(change(1<=4);lia) Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(scratch_split_setup pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz1abf.

Module Qz1ac0.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.

Import Qz53b Qz189 Qz15a.
Import Qz53e Qz535.
Import Qz52b Qz176.
Import Qz1abe Qz1ab7 Qz1ab4 Qz1ab5 Qz16e7 Qz1abf.
Theorem scratch_second_set {F}(s t:state 64 F)tab keys nodes ord parent key value ret:
scratch_table_order tab keys nodes ord parent 24 4 ->frame_record parent ->
apart_singleton s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,outside_deletion parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(scratch_singleton_root s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as(( _ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & _ & Tag & _).
assert(Tree:ordered_nodes s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Oe:ordered_nodes entry nodes(n2w 20*n2w 8)%w (fun i=>i=n2w 1)(fun _=>n2w(20*8))) by(rewrite word_mul_n2w;exact Tree).
destruct(lookup_terminal_result entry z tab (n2w 20) nodes(n2w 1) _ _ val eq_refl Len Ns Root Oe eq_refl Call) as (leaf & -> & Valid & Terminal).
change(leaf=n2w 1) in Valid;subst leaf.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")(n2w 1)) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite L in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:apart_singleton st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(apart_singleton(state_frame st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(state_frame s)a);rewrite <-F0.
apply(scratch_singleton_comparison st0 last tab keys nodes ord parent (keys+n2w 1*n2w 24)%w key value ret Region Fr S0 (mapped_preserved _ entry _ _ Call M)).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End Qz1ac0.

Module Qz1ac1.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz531.
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz53b Qz554 Qz153 Qz187 Qz161 Qz8c Qz49 Qz183 Qz179 Qz50.

(* The linked (non-strict) form of ordered_nodes: every live node has its bit field, at most the key width, and an
   internal live node (bit below the key width) has live children. The walks only use this part, and it is kept by
   every set without key-routing facts. *)
Definition linked_nodes {F} (s:state 64 F) nodes bits (live:word 64->Prop) (tag:word 64->word 64) :=
forall i, live i -> valid_field s nodes i 24 (tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,valid_field s nodes i 8 l /\ valid_field s nodes i 16 h /\ live l /\ live h).



Lemma leaf_walk_linked {F} (s t:state 64 F) nodes bits live tag i :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct (bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists (n2w 0);auto. }
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.
Theorem lookup_linked_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> linked_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(leaf_walk_linked entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
Theorem insertion_walk_linked {F} (s t:state 64 F) nodes bits live tag d :
linked_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ linked_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h res B I D Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:split;[lazymatch goal with |-walk_positions (set_var _ (ValWord ?child) _) _ =>exists child,i end;
split;[apply bind_same|split;[assumption|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]|].
all:split;[exact O|split];repeat (apply bind_other;[discriminate|]);assumption. }
assert (Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try (destruct(Repeat eq_refl) as (Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.
Theorem insertion_setup_linked {F} (s t:state 64 F) tail nodes root bits live tag d ret :
linked_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<=w2n bits ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,walk_positions u live /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
assert (Pos:walk_positions entry live).
{ exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]. }
exists u,fin;split.
- exact(insertion_walk_linked entry u nodes bits live tag d O ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Pos Loop).
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz1ac1.

Module Qz1ac2.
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
Import Qz1 Qzc Qz10 Qz160 Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.


Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1ab4 Qz529 Qz548 Qz527 Qz1ab5.
Import Qz1ab6 Qz1ab8 Qz1ab7 Qz1ab9 Qz16e8 Qz17c Qz554 Qz179 Qz15a Qz50 Qz5a3 Qz59b Qz189 Qz176 Qz53b Qz154 Qz16f Qz15c Qz1ac0 Qz1ac1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The relink stores and the internal split of htab_set's insert path on a table in any placement. *)
Lemma relink_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R & _ & Rn & _)(S & _ & Sn & _) BI BL BN BP T Ns I Lf N P Run.
destruct(insertion_relink_values s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->a<>node_field_word nodes i(n2w off)).
{ intros i off B O;apply(node_cell_apart a nodes i cap off B ltac:(cbn in O;lia) Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(header_word_apart a tab 56 ltac:(lia) R S).
unfold relink_word_pairs in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try (symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=node_field_word nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption) ltac:(cbn;auto 6) Eq)end].
Qed.
Lemma internal_split_apart {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64) stride cap ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->distinct_leaf_arrays tab nodes ord cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->
unused_node_header s tab ni cw ->leaf_table_slot s tab 40 nodes ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(unused_internal_words entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~internal_cells nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,initialized_word_elsewhere by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);apply(proj1(distinct_leaf_addresses _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R & _ & Rn & _);destruct Ap as(S & _ & Sn & _).
apply Keep;[exact(header_word_apart a tab 64 ltac:(lia) R S)|exact(internal_cells_apart a nodes ni cap BI Rn Sn)].
Qed.

(* The insert path's two allocations (leaf at next, internal node at next+1) and the relink, for any capacity and
   placement, with walk positions n, p <= cap and next+1 <= cap. *)
Lemma allocation_pair_apart {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:unused_node_header pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(internal_split_apart pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);
try (rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.

(* The whole insert path after first_diff: the walk (insertion_setup_positions: n live, p zero or live) then the
   allocation pair, for an ordered tree whose live indices are <= cap. *)
Lemma insert_path_apart_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(allocation_pair_apart u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li) Bp Small Mu _ _ _ I P Tail).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



(* After find_leaf: memeq selects the update of the found leaf's value or the general insert path. *)





(* htab_set on a populated ordered table (live root, live indices nonzero and <= cap) with room for two more nodes:
   every word apart from the header and the three arrays is kept. *)





Lemma comparison_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/(~(w2n next+1<=cap /\w2n pos<cap) /\exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)];
[left;change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_existing_footprint pre fin nodes leaf value ret(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up)as(_ & Keep).
destruct Room as(_ & _ & Rn & _);destruct Ap as(_ & _ & Sn & _).
exact(Keep a(node_cell_apart a nodes leaf cap 8 Bl ltac:(lia) Rn Sn)).
- destruct(classic(w2n next+1<=cap /\w2n pos<cap))as[(Nx & Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_apart_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret
Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_cases_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(match comparison_cases_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Small Bsz ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End with
|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz1ac2.

Module Qz1ac3.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz1ac2 Qz1ab8 Qz1ab7 Qz17d Qz182 Qz16e8 Qz1ab9 Qz16e7 Qz554 Qz179 Qz15a Qz50 Qz5a3 Qz59b Qz189 Qz176 Qz53b Qz154 Qz16f Qz15c Qz1ac0 Qz1ac1.
Import Qz519 Qz5ab Qz544 Qz181 Qz989 Qz183 Qz15e Qz644 Qz17c Qz159 Qz64 Qz46.

Import Qz645 Qz17f Qz1ab6 Qz15f Qza4 Qz4c Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* htab_grow in any header placement: each stage allocates a fresh block below heap_limit, copies the old array into
   it and stores the new pointer in the header, so every word at or above heap_limit and apart from the header is kept. *)
Definition growth_entry_any {F}(s:state 64 F) tab heap cap stride:=
code s=guest_table /\has_word s(strlit "t")tab /\growth_locals s cap stride /\
has_word s(strlit "ncap")(n2w(2*cap)) /\heap_ptr_at s heap /\w2n heap<=w2n heap_limit.
Lemma grow_stage_keep {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64) ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),growth_entry_any w tab next cap stride /\
(forall a,w2n heap_limit<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\
memory w(tab+n2w off)%w=panSem.Word heap /\w2n heap+(2*cap+1)*d<=w2n next /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit) E.
destruct(heap_bind_range key _ _ s t heap _ ret Code Hp Limit(growth_amount_named _ _ _ _ _ N(Width _ Loc)) E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:has_word u(strlit "t")tab /\growth_locals u cap stride /\has_word u(strlit "ncap")(n2w(2*cap)) /\has_word u key heap).
{ destruct Loc as(Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(table_arg off)_ heap((cap+1)*d)Cu Dest(grow_amount_eval _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ copy_globals_env(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:has_word v(strlit "t")tab)by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v key heap)by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(stored_word _ _ _(Var Local key)_ _(increment_eval v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lw & Gw).
assert(Tw:has_word w(strlit "t")tab)by(unfold has_word;rewrite Lw;exact Tv).
assert(Locw:growth_locals w cap stride)by(unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert(Nw:has_word w(strlit "ncap")(n2w(2*cap)))by(unfold has_word;rewrite Lw,Lv;exact Nu).
assert(Hw:heap_ptr_at w next)by(unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.

Definition grow_keep_spec {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma grow_stage_spec {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->growth_header_offset off ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@grow_keep_spec F cap stride q ->@grow_keep_spec F cap stride(grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(grow_stage_keep key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & w & fin & Ew & Keep & _ & _ & End & Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma grow_finish_keep {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_ & T & _ & N & _) E a A16 A80.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & _ & Other2).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma grow_finish_cap {F}(s t:state 64 F) tab heap cap stride ret:growth_entry_any s tab heap cap stride ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_ & T & _ & N & _) E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & _).
rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
exact Stored.
Qed.
Lemma grow_finish_spec {F} cap stride:@grow_keep_spec F cap stride grow_finish.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(grow_finish_keep s t tab heap cap stride ret Entry E a);apply Apart;unfold growth_header_offset;lia.
Qed.

(* Whole htab_grow, mixed layout: the header may be anywhere (e.g. scratch), the new arrays come from alloc below
   heap_limit; every word at or above heap_limit and apart from the header is kept. *)
Theorem grow_keeps_above_heap_fields {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert (Post:@grow_keep_spec F cap stride grow_arrays).
{ unfold grow_arrays;apply (grow_stage_spec _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (grow_stage_spec _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply grow_finish_spec. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart) end.
unfold growth_entry_any,growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.




(* The grow call and htab_new_node (either branch) with the header at or above heap_limit (mixed layout). *)





(* The relocated nodes array: after htab_grow the header's nodes slot names a fresh block of (2cap+1) nodes between
   the old heap pointer and heap_limit. *)
Theorem grow_nodes_slot {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns,memory t(tab+n2w 40)%w=panSem.Word ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & S1 & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & Slot & S2 & End2 & R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
assert(Off:forall off,growth_header_offset off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply offset_equal in Eq;[lia|reflexivity|unfold growth_header_offset in O;change(dimword 64) with 18446744073709551616;lia]. }
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & K3 & _ & _ & End3 & R3).
rewrite<-R3,(grow_finish_keep w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold growth_header_offset;lia]|apply Off;unfold growth_header_offset;lia|apply Off;unfold growth_header_offset;lia].
- destruct E2 as(_ & _ & _ & _ & _ & L2);lia.
Qed.

(* The header after htab_grow in the mixed layout: capacity doubled, nodes slot fresh below heap_limit, and the other
   header fields (0, 8, 24, 56, 64, 72) kept. *)
Theorem grow_header_above {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 80=panSem.Word(n2w(2*cap)) /\
(forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->gas_cell t tab off=gas_cell s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold gas_cell;apply(grow_keeps_above_heap_fields s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite frame_slot_offset by lia;lia.
- intros o G Eq;apply offset_equal in Eq;unfold growth_header_offset in G;[lia|change(dimword 64) with 18446744073709551616;lia|change(dimword 64) with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_keep(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & _ & End1 & R1).
destruct(grow_stage_keep(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & _ & _ & End2 & R2).
destruct(grow_stage_keep(strlit "order")48(Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)as(n3 & w3 & f3 & E3 & _ & _ & _ & End3 & R3).
unfold gas_cell;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(grow_finish_cap w3 f3 tab n3 cap stride ret E3 End3).
Qed.

Lemma grow_call_header_above {F}(s t:state 64 F) tab heap cap stride next:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
has_word t(strlit "t")tab /\node_header t tab(n2w 0)next(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body)) as Dom.
destruct(grow_header_above en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(grow_nodes_slot en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold has_word;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(grow_keeps_above_heap_fields en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\gas_cell mid tab off=panSem.Word w);rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _ (or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _ (or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.

(* htab_new_node when it grows (cap < next), header at or above heap_limit. *)
Theorem new_node_grow_above {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->(forall off,(growth_header_offset off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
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
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.

(* htab_new_internal when its allocation grows, header at or above heap_limit: the internal node is written in the
   fresh nodes array, so every word above heap_limit apart from the header is kept. *)
Theorem new_internal_grow_above {F}(s t:state 64 F) tab heap cap stride next bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,leaf_table_slot t tab 40 ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n heap_limit<=w2n cell ->seg_apart cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_above entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & _ & Up) & Keep).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns) by exact Ns.
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall cell,w2n heap_limit<=w2n cell ->~internal_cells ns next cell).
{ intros cell High;apply(internal_cells_apart cell ns next(2*cap) Bound Rn);right;lia. }
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,initialized_word_elsewhere by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,initialized_word_elsewhere by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply header_word_apart;[unfold growth_header_offset in O;lia|exact Rt|exact Apart].
Qed.

(* The insert path's internal allocation crossing capacity (cap < ni <= 2cap) and the relink, header at or above
   heap_limit: every word above heap_limit apart from the header is kept. *)
Theorem growing_split_above {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
node_header s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
w2n heap_limit<=w2n a ->seg_apart a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(new_internal_grow_above entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by exact(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Room:table_room tab ns ns ns 32(2*cap))by(unfold table_room;repeat split;lia).
assert(Ap:table_apart a tab ns ns ns 32(2*cap))by(unfold table_apart,seg_apart;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab ns ns ns ni nl n p a 32(2*cap) ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.

(* The crossing allocation pair (third distinct key): the leaf at next=cap fits, the internal node at cap+1 grows.
   With the header at or above heap_limit, every word above heap_limit apart from the old table segments is kept. *)
Theorem crossing_pair_above {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(growing_split_above pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try (rewrite Ni;lia);try lia;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma insert_path_crossing_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(crossing_pair_above u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li) Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



Theorem comparison_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(comparison_cases_linked s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia) Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:heap_ptr_at pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_crossing_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New High).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem populated_set_above_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n heap_limit<=w2n a ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(comparison_above_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz1ac3.

Module Qz1ac4.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qz63 Qzc Qz10 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz4b Qz4d Qz49 Qz3c Qz15f Qz15b Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz3 Qz5 Qz7 Qz157 Qz159 Qz15a Qz541 Qz540 Qz542 Qz56b Qz1ac1 Qz17d Qz46 Qz64 Qz1ab2 Qz16e6 Qz16e7 Qz67b Qz15c Qz544 Qz17c Qz527 Qz51b Qz519 Qz160 Qz51c Qz183 Qz16e8 Qz182 Qz1ab9 Qz1ab6 Qz59b Qz189 Qz5a3 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0 Qz1ab3 Qz161 Qz4c Qz7f Qz1 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Post-set preservation of the linked tree, placement-generic (nodes_separate only). *)
Lemma node_field_unique(nodes i j:word 64) cap x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n) in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off) by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes i (n2w x) cap),(bounded_node_field nodes j (n2w y) cap) in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j) by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma replay_cell path(m:word 64->word_lab 64) c:
replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w /\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(apply_word dst w m))as[E|(v & E & In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold apply_word;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.

Ltac refute_field NoAlias Hdr :=
match goal with
| E:node_field_word ?nodes ?a(n2w ?x)=node_field_word ?nodes ?b(n2w ?y) |- _ =>
exact(NoAlias a b x y ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia)
ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in *;contradiction]) E)
| E:(?tab+n2w 56)%w=node_field_word ?nodes ?b(n2w ?y) |- _ =>exact(Hdr b y ltac:(assumption) ltac:(lia) E)
end.

Theorem relink_linked {F}(s t:state 64 F) tab nodes cap ni nl n p d bits live tag ret:
nodes_separate tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
d<>bits ->w2n d<=w2n bits ->
linked_nodes s nodes bits live tag ->valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
pose proof Sep as(Rt & Rn & HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->
node_field_word nodes i(n2w x)<>node_field_word nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(node_field_unique nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>node_field_word nodes i(n2w x)).
{ intros i x B X;apply(header_outside_nodes tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w /\List.In(c,w)
[(node_field_word nodes ni(n2w 0),p);(node_field_word nodes nl(n2w 0),ni);(node_field_word nodes n(n2w 0),ni);
(node_field_word nodes ni(n2w 8),lo);(node_field_word nodes ni(n2w 16),hi);(dst,ni)])
by(intros c;rewrite Mem;apply replay_cell).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(node_field_word nodes j(n2w 24))=memory s(node_field_word nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(node_field_word nodes j(n2w 24)))as[E|(w & _ & In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(node_field_word nodes ni(n2w 8))=panSem.Word lo /\memory t(node_field_word nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold apply_word.
destruct Target as[->|[->| ->]];split;
repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
first[constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]] end;reflexivity. }
intros i Live;unfold inserted_tag.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold inserted_live;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt & W & Edges).
split;[split;[unfold node_link;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l & h & Vl8 & Vh16 & Ll & Lh).
assert(Child:forall k c,(k=8 \/k=16) ->node_link s nodes i k c ->
node_link t nodes i k c \/node_link t nodes i k ni).
{ intros k c K Old;unfold node_link in *;destruct(Cell(node_field_word nodes i(n2w k)))as[E|(w & E & In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;
destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16];
[exists l,h|exists l,ni|exists ni,h|exists ni,ni];
(split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);
unfold inserted_live;auto.
Qed.

Lemma linked_keep {F}(s t:state 64 F) nodes bits live tag:
memaddrs t=memaddrs s ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(node_field_word nodes j(n2w k))=memory s(node_field_word nodes j(n2w k))) ->
linked_nodes s nodes bits live tag ->linked_nodes t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V & M) & W & E).
split;[split;[unfold node_link;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & Ll & Lh);exists l,h.
split;[split;[unfold node_link;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold node_link;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

(* A new leaf at next (in capacity) keeps the linked tree of the nodes below next. *)
Lemma leaf_linked {F}(s t:state 64 F) tab next size stride keys nodes order pos cap value ret bits live tag:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i,live i ->w2n i<=cap /\i<>next) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->linked_nodes t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist & _ & Pos & Width & _ & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
apply(linked_keep s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(node_field_word nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(bounded_node_field nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(distinct_leaf_addresses tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd & _ & Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(apart_unused_leaf s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold segment_apart in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off & In & Eq);destruct(node_field_unique nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia) Eq)as(Ej & _);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia) Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia) Kw(eq_sym Eq)).
Qed.

(* A new internal node at next (no growth) keeps the linked tree of the nodes below next and carries its bit. *)
Lemma internal_linked {F}(s t:state 64 F)(tab nodes next cw bit:word 64) cap ret bits live tag:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cw ->w2n next<=w2n cw ->leaf_table_slot s tab 40 nodes ->
nodes_separate tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap /\i<>next) ->
memaddrs s(node_field_word nodes next(n2w 24)) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\linked_nodes t nodes bits live tag /\valid_field t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(unused_internal_words s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret & Words).
pose proof Sep as(Rt & Rn & _).
split;[exact Ret|split].
- apply(linked_keep s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
rewrite Words,initialized_word_elsewhere.
+ destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(header_outside_nodes tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+ intros(off & In & Eq);destruct(node_field_unique nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia) Eq)as(Ej & _);exact(Nj Ej).
- split;[unfold node_link;rewrite Words;unfold initialized_word,internal_fields|rewrite Dom;exact M24].
destruct(decide(_=node_field_word nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.

Lemma relink_header {F}(s t:state 64 F) tab nodes cap ni nl n p ret:
nodes_separate tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
(memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>node_field_word nodes i(n2w x)).
{ intros i x off B X O;apply(header_outside_nodes tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt & _).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with |-replay_links ?path _ _=_ =>destruct(replay_cell path(memory s)(tab+n2w off)%w)as[E|(w & _ & In)];[exact E|exfalso] end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];
lazymatch type of E with
|node_field_word nodes ?i(n2w ?x)=_ =>exact(Node i x off ltac:(assumption) ltac:(lia) O(eq_sym E))
|(tab+n2w 56)%w=_ =>exact(Off 56 off ltac:(lia) O ltac:(lia) E)
end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold apply_word.
+ destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+ repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with node_field_word nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption) ltac:(lia) ltac:(lia) E) end);destruct(decide(a=b));[contradiction|clear D] end;reflexivity.
+ repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with node_field_word nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption) ltac:(lia) ltac:(lia) E) end);destruct(decide(a=b));[contradiction|clear D] end;reflexivity.
Qed.


Lemma layout_transfer {F}(s t:state 64 F) tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s ->
(forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->apart_insertion_layout t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A & B & C & E & G & H & L0 & L8 & L32 & L40 & L24 & L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w In(Dm & V);split;[rewrite D;exact Dm|unfold gas_cell;rewrite K by exact In;exact V]. }
refine(conj A (conj B (conj C (conj E (conj G (conj H (conj (Tr 0 _ _ L0) (conj (Tr 8 _ _ L8) (conj (Tr 32 _ _ L32) (conj (Tr 40 _ _ L40) (conj (Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F) tab free next cap stride:memaddrs t=memaddrs s ->
(forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
node_header s tab free next cap stride ->node_header t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm & V);split;[rewrite D;exact Dm|unfold gas_cell;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as -> _;cbn;auto 5.
Qed.

(* The in-capacity allocation pair and relink: the linked tree gains the leaf at next and the internal node at
   next+1, the header advances next by two, the layout counts one more leaf, and the root is kept or becomes the
   internal node. *)
Theorem allocation_pair_linked {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64) size stride cap value ret live tag:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride /\apart_insertion_layout t tab keys nodes ord(pos+n2w 1)%w size stride cap /\
(leaf_table_slot t tab 56 root \/leaf_table_slot t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(leaf_linked entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call) as Lz.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:leaf_table_slot z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold gas_cell;rewrite(apart_unused_leaf entry z tab next size stride keys nodes ord pos cap value(ValWord next) M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite frame_slot_offset by lia;unfold segment_apart in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia) _ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia) ltac:(lia) ltac:(lia)).
- exact(Off 56 64 ltac:(lia) ltac:(lia) ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")bit)by(apply bind_other;[discriminate|exact Bit]).
cbn [extra.OPT_MMAP eval] in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st) in * end.
assert(Head2:unused_node_header entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Nsz & _).
assert(Ns2:leaf_table_slot entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(unused_internal_words entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> & Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2)) as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap /\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(internal_linked entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia) LiveB2
ltac:(change(memaddrs z(node_field_word nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia) ltac:(cbn;auto 6))) Lz Call2)as(_ & Lz2 & Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,initialized_word_elsewhere.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia) D E)|reflexivity].
- intros(k & In & E);destruct(distinct_leaf_addresses tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia) ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,initialized_word_elsewhere;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k & In & E);destruct(distinct_leaf_addresses tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia) ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 64(n2w k)ltac:(lia) _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:valid_field z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24 & M24);split;[unfold node_link;rewrite Words,initialized_word_elsewhere|change(memaddrs z2(node_field_word nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k & In & E);destruct(node_field_unique nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia) ltac:(lia) ltac:(cbn in In;lia) E)as(Ej & _).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:has_word pre2(strlit "t")tab)by(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:leaf_table_slot pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold gas_cell;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(node_field_word nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(node_field_word nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(node_field_word nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia) In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:linked_nodes pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:valid_field pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:valid_field pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(relink_linked pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia) B Bn Bp
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L)) ltac:(intro E;rewrite E in Bb;lia) Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))
Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as Lfin.
destruct(relink_header pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia) B Bn Bp Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as(Dfin & Hkeep & R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as -> _;
first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold gas_cell;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+ rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+ exact N64.
+ rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+ rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(layout_transfer z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold gas_cell]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

(* The existing-key update writes only the found leaf's value word: the linked tree and every header word stay. *)
Lemma update_linked {F}(s t:state 64 F)(tab nodes leaf:word 64) cap value ret bits live tag:
nodes_separate tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->
linked_nodes s nodes bits live tag ->evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_nodes t nodes bits live tag /\memaddrs t=memaddrs s /\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(update_existing_footprint s t nodes leaf value ret Ns L V Run)as(Dom & Keep).
pose proof Sep as(_ & Rn & _).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;
exact(header_outside_nodes tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia]) Oo E)]].
intros i Li;destruct(O i Li)as((V24 & M24) & W & E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(node_field_word nodes i(n2w 24))=memory s(node_field_word nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(node_field_unique nodes i leaf cap 24 8 Rn Bi(Bound _ Ll) ltac:(lia) ltac:(lia) Eq)as(_ & X);discriminate X. }
split;[split;[unfold node_link;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & L1 & L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(node_field_word nodes i(n2w k))=memory s(node_field_word nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(node_field_unique nodes i leaf cap k 8 Rn Bi(Bound _ Ll) Kb ltac:(lia) Eq)as(X & _);exact(Ni X). }
split;[split;[unfold node_link;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold node_link;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

Definition linked_post {F}(t:state 64 F) tab keys nodes ord pos next root size stride cap live tag:=
linked_nodes t nodes(n2w size*n2w 8)%w live tag /\node_header t tab(n2w 0)next cap stride /\
apart_insertion_layout t tab keys nodes ord pos size stride cap /\leaf_table_slot t tab 56 root.

(* After find_leaf on a populated table within capacity: the update keeps the table, the insert adds the leaf at
   next and the internal node at next+1. *)
Lemma comparison_post {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_linked pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(linked_post(state_frame t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(layout_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold gas_cell;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(allocation_pair_linked u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
ltac:(intros j k Bj In;change(memaddrs(state_frame u)(node_field_word nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))
Nx Ps Small Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(state_frame u)=memaddrs(state_frame s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+ change(linked_post(state_frame t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(linked_post(state_frame t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem populated_set_post {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Lr Call) as (leaf & -> & Valid & Tag).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.

assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(state_frame st0)=memaddrs(state_frame s));rewrite F0;reflexivity).
destruct(comparison_post st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head) KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In)) Nx Ps Small Bsz Live
ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Lr
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Valid Tg Mst
ltac:(unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K) Adr
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V) End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.

(* The empty-table branch: the leaf at next becomes the root; the linked tree is that single leaf. *)
Lemma first_insert_post {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64) size stride cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
linked_post t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24 & _ & -> & _ & Next & Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(D56 & Slot & Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as Dp.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd & _ & _).
pose proof Dist as(Rt & _).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s /\linked_post post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold node_link;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia) ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(layout_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.

Theorem empty_set_post {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
linked_post t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by
(change(apart_insertion_layout z tab keys nodes order pos size stride cap);unfold apart_insertion_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
destruct(first_insert_post st0 fin tab idx keys nodes order pos size stride cap value ret(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R)as(Df & Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.

Lemma linked_iff {F}(s:state 64 F) nodes bits live live' tag tag':
(forall i,live' i <->live i) ->(forall i,live i ->tag' i=tag i) ->
linked_nodes s nodes bits live tag ->linked_nodes s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V & W & E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l & h & A & B & C & D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.

(* The union invariant for a deletion table whose header and arrays are fixed (no growth yet). *)
Definition linked_table {F}(s:state 64 F) tab keys nodes ord size stride cap:=
exists pos next root tag,linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\N.Even cap /\cap<dimword 64 /\size*8<dimword 64 /\(size=20 \/size=52).

Lemma plus_one_word(w:word 64) n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.

Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.

(* One htab_set on a linked table strictly below its growth point keeps the invariant. *)
Theorem linked_set_step {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64) tag size stride cap value ret:
linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) ->
w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\linked_table t tab keys nodes ord size stride cap.
Proof.
intros(O & Head & Lay & Rs) KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h & Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(node_field_word nodes i(n2w k)))
by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1 & R0 & P0)|(Rr & Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(empty_set_post s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs) Head ltac:(lia) Pc Lay Run)as(Dt & Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite plus_one_word with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite plus_one_word with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+ apply(linked_iff t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+ split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(populated_set_post s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width
ltac:(intros i L;exact L) O Rr Rs M T K V Run)as(Dt & [Same|(bit & root' & Bb & Rr' & Post)]);split;try exact Dt.
+ exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+ assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply plus_one_word with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite plus_one_word with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply plus_one_word with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
* apply(linked_iff t nodes _(inserted_live(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold inserted_live;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
* split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End Qz1ac4.

Module Qz1ac5.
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

Import Qz645 Qz519 Qz5ab Qz544 Qz51b Qz1ac4 Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.

(* The node-array memcpy into a fresh block below the source (mixed layout: scratch source, heap destination). *)
Lemma disjoint_node_array_down blocks(src dst:word 64):
w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->disjoint_array_words blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n) in Same;rewrite !frame_slot_offset in Same by lia;lia.
Qed.



Lemma node_array_copy_any {F}(s t:state 64 F) de se ne(src dst:word 64) blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->disjoint_array_words blocks src dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(aligned_array_copy blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call) as (_ & Target).
intros i lane I L;change(memory u(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane)))).
rewrite !array_field_address,Target by lia;reflexivity.
Qed.

Lemma heap_bind_domain {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t /\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
(* One growth stage with its exact block and frame: the fresh block is [heap, heap+(cap+1)*d) of an allocation ending
   at heap_next; every other cell apart from the header slot is kept, and memaddrs stay. *)
Lemma grow_stage_frame {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64) ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(u v w fin:state 64 F),growth_entry_any w tab next cap stride /\next=heap_next heap(n2w((2*cap+1)*d)) /\
w2n heap+(2*cap+1)*d<=w2n next /\memory u=memory s /\has_word u key heap /\has_word u(strlit "t")tab /\code u=guest_table /\growth_locals u cap stride /\
evaluate(copy_call(Var Local key)(table_arg off)(grow_amount(strlit "nodecap")width),u)=(None,v) /\
(forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap /\
unchanged_around_bytes u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s /\memaddrs w=memaddrs s /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit) E.
destruct(heap_bind_domain key _ _ s t heap _ ret Code Hp Limit(growth_amount_named _ _ _ _ _ N(Width _ Loc)) E)
as(u & fin & next & Nx & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & Gres & Du).
assert(U:has_word u(strlit "t")tab /\growth_locals u cap stride /\has_word u(strlit "ncap")(n2w(2*cap)) /\has_word u key heap).
{ destruct Loc as(Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(table_arg off)_ heap((cap+1)*d)Cu Dest(grow_amount_eval _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ copy_globals_env(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:has_word v(strlit "t")tab)by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v key heap)by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(stored_word _ _ _(Var Local key)_ _(increment_eval v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lw & Gw).
assert(Tw:has_word w(strlit "t")tab)by(unfold has_word;rewrite Lw;exact Tv).
assert(Locw:growth_locals w cap stride)by(unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert(Nw:has_word w(strlit "ncap")(n2w(2*cap)))by(unfold has_word;rewrite Lw,Lv;exact Nu).
assert(Hw:heap_ptr_at w next)by(unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj (conj Cw (conj Tw (conj Locw (conj Nw (conj Hw Lim))))) (conj Nx (conj Space (conj Mu (conj Dest (conj Tu (conj Cu (conj Locu (conj Copy (conj Other (conj Slot (conj Outside (conj Du (conj Dw (conj End (conj Result Gres)))))))))))))))).
Qed.

Lemma grow_finish_globals {F}(s t:state 64 F) ret:evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
rewrite(return_zero_state _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(store_keeps_bindings _ _ _ _ Put)),(proj2(store_keeps_bindings _ _ _ _ First));reflexivity.
Qed.

(* htab_grow with the header at or above heap_limit: fresh keys, nodes and order blocks, in that order, between the
   old heap pointer and heap_limit, with the node words up to cap copied from the old nodes array. *)
Theorem grow_copy_above {F}(s t:state 64 F)(tab heap nodes:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 40 nodes ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\heap_ptr_at t hp /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80 & C80)(D8 & C8)(D40 & C40) An NH Place Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D80 C80) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp D8 C8) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st) in End end.
assert(E0:growth_entry_any e0 tab heap cap stride).
{ unfold growth_entry_any,growth_locals,has_word,e0,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold grow_arrays in End.
destruct(grow_stage_frame(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl)) Rt E0 End)
as(n1 & u1 & v1 & w1 & f1 & E1 & Nx1 & Sp1 & Mu1 & Dk1 & Tu1 & Cu1 & Lu1 & Cp1 & Oth1 & Sl1 & Out1 & Du1 & Dw1 & End1 & R1 & G1).
destruct(grow_stage_frame(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl))) Rt E1 End1)
as(n2 & u2 & v2 & w2 & f2 & E2 & Nx2 & Sp2 & Mu2 & Dk2 & Tu2 & Cu2 & Lu2 & Cp2 & Oth2 & Sl2 & Out2 & Du2 & Dw2 & End2 & R2 & G2).
destruct(grow_stage_frame(strlit "order")48(panLang.Const(n2w 8))grow_finish cap stride 8 w2 f2 tab n2 ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl))) Rt E2 End2)
as(n3 & u3 & v3 & w3 & f3 & E3 & Nx3 & Sp3 & Mu3 & Dk3 & Tu3 & Cu3 & Lu3 & Cp3 & Oth3 & Sl3 & Out3 & Du3 & Dw3 & End3 & R3 & G3).
pose proof E3 as(_ & _ & _ & _ & Hp3 & Lim3).
pose proof E2 as(_ & _ & _ & _ & _ & Lim2).
pose proof E1 as(_ & _ & _ & _ & _ & Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->
w2n(node_field_word base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(bounded_node_field base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn) as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,frame_slot_offset in Eq by lia;unfold segment_apart in NH;lia. }
assert(Disj:disjoint_array_words(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply disjoint_node_array_down;lia.
- apply disjoint_node_array_words;[lia|pose proof(w2n_lt heap_limit);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(grow_finish_keep w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n heap_limit<=w2n(tab+n2w off)%w)by(intros off O;rewrite frame_slot_offset by lia;lia).
assert(Read40:eval u2(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold gas_cell;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(grow_amount(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(grow_amount_eval u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(node_array_copy_any u2 v2(Var Local(strlit "nodes"))(table_arg 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)
An An1 Disj ltac:(pose proof(w2n_lt heap_limit);lia) Cp2) as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(grow_finish_globals w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt heap_limit);lia)) as W.
assert(Ne:forall off,off<88 ->node_field_word n1 i(n2w(8*lane))<>(tab+n2w off)%w)
by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,frame_slot_offset in Eq by lia;lia).
change(memory last(node_field_word n1 i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia) L),Mu2;exact(Src i lane I L).
Qed.

(* Node fields of an aligned heap array below the scratch start are ordinary memory. *)
Lemma heap_node_field_domain(nodes i:word 64) cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->
w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(node_field_word nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(node_field_word nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(bounded_node_field nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply heap_word_access;[rewrite W;lia|rewrite W,scratch_val;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.

(* The linked tree carried into a copied node array. *)
Lemma linked_moved {F}(s t:state 64 F) nodes ns bits live tag:
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(node_field_word ns j(n2w k))=memory s(node_field_word nodes j(n2w k))) ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(node_field_word ns j(n2w k))) ->
linked_nodes s nodes bits live tag ->linked_nodes t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V & _) & W & E).
split;[split;[unfold node_link;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & _) & (Vh & _) & Ll & Lh);exists l,h.
split;[split;[unfold node_link;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold node_link;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.

Definition grown_arrays {F}(t:state 64 F)(tab heap ns os hp:word 64) cap stride:=
memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\heap_ptr_at t hp.

Lemma grow_call_copy {F}(s t:state 64 F)(tab heap nodes:word 64) cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 40 nodes ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(grow_copy_above en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)
as(ns & os & hp & A & B & C & D & G & H & I & J & K & L & M & Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.

Lemma node_finish_globals {F}(s t:state 64 F) r:code s=guest_table ->evaluate(node_finish,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ copy_globals_env node_finish eq_refl s t _ C E). Qed.

(* htab_new_node on its grow branch (cap < next), scratch header: the copied arrays, the doubled header, and every
   other header word kept. *)
Theorem new_node_grow_copy {F}(s t:state 64 F)(tab heap nodes next:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->leaf_table_slot s tab 40 nodes ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dall.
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
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_above two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40) Fit Large Guard)
as(Tu & Hu & _ & Frame).
destruct(grow_call_copy two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)
as(ns & os & hp & Arr & Copy).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(node_finish_globals u finish _ Cu End) as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpu).
change(ret=ValWord next /\node_header finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs finish=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays finish tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory finish(node_field_word ns i(n2w(8*lane)))=memory s(node_field_word nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite frame_slot_offset by(cbn in In;lia);lia|].
intros o O;apply Off;unfold growth_header_offset in O;cbn in In;lia.
- exists ns,os,hp;split.
+ refine(conj _ (conj _ (conj _ (conj B1 (conj B2 (conj B3 (conj B4 (conj Al1 (conj Al2 (conj Al3 _)))))))))).
* rewrite Fin by(apply Off;lia);exact A32.
* rewrite Fin by(apply Off;lia);exact A40.
* rewrite Fin by(apply Off;lia);exact A48.
* unfold heap_ptr_at;rewrite Gf;exact Hpu.
+ intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(bounded_node_field ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt heap_limit);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite frame_slot_offset in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt heap_limit);lia.
Qed.

(* htab_new_internal crossing capacity, scratch header: the linked tree (live indices <= cap) now lives in the fresh
   nodes array, the new node carries its bit, and the header advanced next with the doubled capacity. *)
Theorem new_internal_grow_copy {F}(s t:state 64 F)(tab heap nodes next bit:word 64) cap stride ret bits live tag:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->leaf_table_slot s tab 40 nodes ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->
aligned 3 nodes ->segment_apart tab 88 nodes((cap+1)*32) ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->w2n i<=cap) ->linked_nodes s nodes bits live tag ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\linked_nodes t ns bits live tag /\
valid_field t ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs t(node_field_word ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_copy entry z tab heap nodes next cap stride id(proj1 M) eq_refl Head S40 Hp Lim Hi Rt ltac:(lia) Grow An NH Place Fit Large Node)
as(-> & Hz & Dz & Kz & ns & os & hp & Arr & Copy).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & Doms & Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall c,w2n heap_limit<=w2n c ->~internal_cells ns next c).
{ intros c High(k & In & E);subst c;rewrite(bounded_node_field ns next(n2w k)(2*cap) Rn Bn)in High;
[rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n heap_limit<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite frame_slot_offset by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next /\node_header fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs fin=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,grown_arrays fin tab heap ns os hp cap stride /\linked_nodes fin ns bits live tag /\
valid_field fin ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs fin(node_field_word ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)
by(intros off Oo;rewrite Writes,initialized_word_elsewhere by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ copy_globals_env internal_after_alloc eq_refl pre fin _ Cp Tail) as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+ refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold heap_ptr_at;rewrite Gfin;exact Hpz].
+ apply(linked_moved s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
* intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~internal_cells ns next(node_field_word ns j(n2w k))).
{ intros(o & In & E);destruct(node_field_unique ns j next(2*cap)k o Rn ltac:(lia) Bn ltac:(lia) ltac:(cbn in In;lia) E)as(Ej & _);subst j;lia. }
rewrite Writes,initialized_word_elsewhere by exact Nj.
change(memory z(node_field_word ns j(n2w k))=memory s(node_field_word nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
* rewrite Dall,(proj2 M);apply(heap_node_field_domain ns j(2*cap)k);[lia|rewrite<-limit_val;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+ split;[unfold node_link;rewrite Writes;unfold initialized_word,internal_fields|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=node_field_word ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+ intros k In;rewrite Dfin;exact(Doms k In).
Qed.

(* The crossing allocation pair (next = cap): the leaf at cap goes into the old arrays, the internal node at cap+1
   grows the table into fresh heap arrays, and the relink works there. Post-state: the linked tree with the two new
   nodes in the fresh nodes array, capacity 2cap, header next+2, one more leaf, root kept or the new internal node. *)
Theorem crossing_pair_linked {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64) size stride cap value ret live tag:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,grown_arrays t tab heap ns os hp cap stride /\
linked_nodes t ns(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\apart_insertion_layout t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\
(leaf_table_slot t tab 56 root \/leaf_table_slot t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply offset_equal in E;[contradiction|change(dimword 64) with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(leaf_linked entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call) as Lz.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dz.
destruct(distinct_leaf_addresses tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:leaf_table_slot z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold gas_cell;rewrite(apart_unused_leaf entry z tab next size stride keys nodes ord pos cap value(ValWord next) M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite frame_slot_offset by lia;unfold segment_apart in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia) _ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia) ltac:(lia) ltac:(lia)).
- exact(Off 56 64 ltac:(lia) ltac:(lia) ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")bit)by(apply bind_other;[discriminate|exact Bit]).
cbn [extra.OPT_MMAP eval] in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
assert(Cp:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st) in * end.
pose proof Layout as(_ & _ & _ & _ & _ & _ & L0z & L8z & L32z & Nsz & L24z & L48z).
assert(M2:mapped entry2)by exact(mapped_preserved _ entry _ _ Call M).
assert(Hp2:heap_ptr_at entry2 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(new_internal_grow_copy entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt
Gr ltac:(lia) Small An NH Place Fit Large Bd Lz Call2)as(-> & Hz2 & Dz2 & Kz2 & ns & os & hp & Arr & Lns & Vni & Dni).
assert(Lone:linked_nodes z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(new_internal_grow_copy entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)
M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia) Small An NH Place Fit Large ltac:(intros i ->;lia) Lone Call2)as(_ & _ & _ & _ & ns' & os' & hp' & Arr' & Lnl & _ & _).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:valid_field z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2)) as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:has_word pre2(strlit "t")tab)by(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:leaf_table_slot pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:nodes_separate tab ns(2*cap))by(unfold nodes_separate;pose proof(w2n_lt heap_limit);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:linked_nodes pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:valid_field pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:valid_field pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(relink_linked pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia)) ltac:(intro E;rewrite E in Bb;lia) Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))
Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as Lfin.
destruct(relink_header pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp2(header_read_at _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(bind_same _ _ _)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold has_word,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P) Tail2)as(Dfin & Hkeep & R56').
assert(Cz2:code pre2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ copy_globals_env insertion_relink eq_refl pre2 fin2 _ Cz2 Tail2) as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,grown_arrays fin2 tab heap ns0 os0 hp0 cap stride /\
linked_nodes fin2 ns0(n2w size*n2w 8)%w(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
node_header fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\apart_insertion_layout fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\
(leaf_table_slot fin2 tab 56 root \/leaf_table_slot fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold heap_ptr_at;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_ & _ & Pos0 & Wd & Sz & _).
assert(Slot:forall off w,off<88 ->off<>56 ->leaf_table_slot z2 tab off w ->leaf_table_slot fin2 tab off w).
{ intros off w O1 O2(Dm & Vm);split;[rewrite Dfin;exact Dm|unfold gas_cell;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->leaf_table_slot z tab off w ->leaf_table_slot z2 tab off w).
{ intros off w In(Dm & Vm);split;[rewrite Dz2s;exact Dm|unfold gas_cell;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+ unfold distinct_leaf_arrays,segment_apart;pose proof(w2n_lt heap_limit);lia.
+ unfold segment_apart;lia.
+ pose proof(w2n_lt heap_limit);lia.
+ apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto) L0z)].
+ apply Slot;[lia|lia|exact(Hz2 8 _ (or_intror(or_intror(or_intror eq_refl))))].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+ apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto) L24z)].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:leaf_table_slot z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold gas_cell;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold gas_cell]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

Lemma comparison_post_cross {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\grown_arrays t tab heap ns os hp cap stride /\
linked_post t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:nodes_separate tab nodes cap)by(unfold nodes_separate;unfold segment_apart in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(compared_access_path s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(update_linked pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply bind_other;[discriminate|exact L]) ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(linked_post(state_frame t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(layout_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold gas_cell;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(crossing_pair_linked u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(ns & os & hp & Arr & Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(state_frame u)=memaddrs(state_frame s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:grown_arrays t tab heap ns os hp cap stride)
by(change(grown_arrays(state_frame t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+ change(linked_post(state_frame t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(linked_post(state_frame t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem populated_set_post_cross {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64) live tag size stride cap value ret:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(linked_post t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\grown_arrays t tab heap ns os hp cap stride /\
linked_post t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(inserted_live live(next+n2w 1)%w next)(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Lr Call) as (leaf & -> & Valid & Tag).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.

assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(state_frame st0)=memaddrs(state_frame s));rewrite F0;reflexivity).
assert(Hp0:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(comparison_post_cross st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head) KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In)) Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live
ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Lr
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Valid Tg Mst
ltac:(unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K) Adr
ltac:(unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V) End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End Qz1ac5.

Module Qz1ac6.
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

(* The union invariant of a scratch deletion table: header at tab (at or above heap_limit), arrays either the original
   scratch arrays or heap arrays ending at or below the heap pointer, a linked tree over [1,next), next <= cap. *)
Definition deletion_ready {F}(s:state 64 F)(tab okeys onodes oord:word 64) ocap size stride:=
exists keys nodes ord pos next root tag cap,
linked_post s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\N.Even cap /\2<=cap /\cap<134217728 /\stride<1048576 /\size*8<dimword 64 /\(size=20 \/size=52) /\
aligned 3 nodes /\w2n heap_limit<=w2n tab /\allocated_through sourceBase(globals s) /\
((keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\allocated_through(w2n ord+(cap+1)*8)(globals s))).

Lemma fits_of_bounds cap stride:cap<134217728 ->stride<1048576 ->growth_fits cap stride /\allocated_growth_fits cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.

Lemma range_inserted(live:word 64->Prop)(next:word 64) i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j <->0<w2n j<w2n next) ->
inserted_live live(next+n2w 1)%w next i <->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold inserted_live;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply plus_one_word with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.

(* One htab_set keeps the deletion-table invariant: below the growth point by linked_set_step, at it by the
   crossing into fresh heap arrays (capacity doubled; the bound on cap comes from the arrays fitting below heap_limit). *)
Theorem deletion_step {F}(s t:state 64 F)(tab okeys onodes oord b:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
deletion_ready t tab okeys onodes oord ocap size stride /\memaddrs t=memaddrs s.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(table_run_floor s t(function_body guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity) M Floor Run(or_intror(ex_intro _ _ eq_refl))) as Floor'.
assert(PlaceT:(keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\allocated_through(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk & KE & NO & Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(table_run_floor s t(function_body guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity) M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]);split;try exact Dt.
+ exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+ pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert(Lim:w2n heap_limit=2952790016)by exact limit_val.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite plus_one_word with(n:=dimword 64);try rewrite plus_one_word with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply plus_one_word with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' & H' & L' & R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(linked_iff t ns _(inserted_live(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(inserted_tag tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply range_inserted;[lia|lia|reflexivity]. }
split;[unfold segment_apart;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(heap_node_field_domain ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite plus_one_word with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exists cap;lia|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.

(* The protected-word conclusion of the same step: every word at or above heap_limit apart from the header and the
   original scratch arrays is kept (the current arrays are the original ones or lie below the heap pointer). *)
Theorem deletion_step_keep {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n heap_limit<=w2n a ->table_apart a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run High Apart.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
destruct Floor as(hp & Hpg & Lo & Up).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> & _)|(_ & KE & NO & (hp2 & Hpg2 & L2 & U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as <-.
destruct Apart as(St & _);unfold table_apart,seg_apart;split;[exact St|lia]. }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- apply(populated_set_above_linked s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width Hpg Up Hi Fit Large High O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run).
Qed.

Definition deletion_union_state {F}(start:state 64 F) tab okeys onodes oord ocap size stride(u:state 64 F):=
deletion_ready u tab okeys onodes oord ocap size stride /\memaddrs u=memaddrs start /\
forall a,w2n heap_limit<=w2n a ->table_apart a tab okeys onodes oord stride ocap ->memory u a=memory start a.

(* The whole union into a scratch deletion table: every htab_set the loop reaches targets the table, so the
   invariant, memaddrs and the protected words are carried through any number of iterations and growths. *)
Theorem deletion_union {F}(start t:state 64 F)(tab okeys onodes oord:word 64) ocap size stride rv:
mapped start ->has_word start(strlit "dst")tab ->deletion_ready start tab okeys onodes oord ocap size stride ->
evaluate(function_body guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
deletion_union_state start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(deletion_union_state start tab okeys onodes oord ocap size stride(state_frame t)).
refine(union_iteration_return start(deletion_union_state start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_ (R & D & Keep).
destruct(union_setter_arguments start entry tab(proj1 M) Dst At)as(caller & key & val & _ & T & K & V & _ & _).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:deletion_ready entry tab okeys onodes oord ocap size stride)by exact R.
destruct(deletion_step entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' & D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(deletion_step_keep entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.

Lemma scratch_word_domain(base:word 64) off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->
scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.

(* The fresh scratch deletion table (next 1, capacity 4, empty root) satisfies the union invariant. *)
Theorem fresh_deletion_ready {F}(s:state 64 F)(tab keys nodes ord parent:word 64):
mapped s ->scratch_table_order tab keys nodes ord parent 24 4 ->
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell s tab i=panSem.Word w) ->
aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->allocated_through sourceBase(globals s) ->
deletion_ready s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo & ON & NK & KT & TP).
destruct(reverse_array_separation tab keys nodes ord parent 24 4 Ord)as(Dist & KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n heap_limit=scratchStart)by(rewrite limit_val,scratch_val;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply scratch_word_domain;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->;
(split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));
try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold segment_apart;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);
assert(Fw:w2n(node_field_word nodes i(n2w k))=w2n nodes+w2n i*32+k)
by(rewrite(bounded_node_field nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);
apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];
apply aligned_iff in An;change(w2n nodes mod 8=0)in An;
assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exists 2;reflexivity|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.

(* Words at or above the frame record are apart from a deletion table laid out below it in scratch. *)



(* The live memory of a deletion table: its 88-byte header and its current nodes array, read from the header's own
   nodes and capacity slots (the keys and order contents are not part of the invariant). *)



(* Any writer that keeps the live cells and memaddrs, and does not lower the heap floor, keeps the invariant. *)
End Qz1ac6.

Module Qz1ac7.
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
Import Qz1216 Qz1211 Qz11fc Qz11fa Qz1192 Qz11f7 Qz67b Qzed7 Qz1212 Qz120c.
Lemma valid_return_buffer_frame {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp & old & fresh & warm & dst & cap & Layout & Dst & Cap & Size & Sep)] Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H & Al & Lim & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H.
+ lia.
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ intros a Live;apply Words;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem push_valid_return_buffer {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/ w2n ev<=w2n addr) ->away_stack_fields ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct Side as[L|H].
-- exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr L).
-- exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) addr ltac:(lia) Away).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run).
- intros addr Small;apply Cells;[auto|intros i I;apply scratch_frame_slot_disjoint;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+ right;destruct I as[<-|[<-|[]]];rewrite frame_slot_offset by lia;lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Import Qz487 Qz47f Qz2be Qz120c Qz120d Qz961 Qz7 Qz11f8 Qzef9 Qz485.
Lemma discard_push_valid {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
assert(Ven:valid_return_buffer en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(valid_return_buffer_frame s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
pose proof(push_valid_return_buffer en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(valid_return_buffer_frame z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem message_result_valid_buffer {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
split.
- apply(indexed_stack_phrase_flow (message_result_push p) u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _ (message_result_push_check _ Q) Mu Fr Iu Push).
destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_valid u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr (proj1 Iu) Vu);eassumption.
Qed.
End Qz1ac7.

Module Qz1ac8.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz120d Qz1ac7 Qz1216 Qz47d Qz120b.
Definition retdata_slot_check (offsets:list N):=forallb(fun i=>(i<?280) && negb(i=?144) && negb(i=?216))offsets.
Lemma valid_slot_frame {F}(s t:state 64 F) p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
forallb(bound_slot_routine(member_name names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->
bound_frame_writes(member_name names)offsets p=true ->checked_writes p=true ->retdata_slot_check offsets=true ->
forallb(fun k=>call_global_check k (preserves_key k 6) p)table_global_keys=true ->
evaluate(p,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Low & Roof & _) Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(bound_slots_separate _ _ _ _ _ _ (proj1 M) Ev (slot_globals_checked _ _ EvChecks)(bound_slot_calls_checked _ _ Calls) Writes Dist)as Sep.
exact(run_memory_cell p s a (proj1 M) Sep (p,s)(reached_root _ _) Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280 /\i<>144 /\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A & B) & C);
apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(full_globals_sound k _ (preserves_key_sound k 6) p (proj1(forallb_forall _ _)Keys k I) s t r (proj1 M) Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite frame_slot_offset in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.




Corollary accounting_valid_buffer {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(valid_slot_frame s t failed_accounting r ev accounting_helpers accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End Qz1ac8.

Module Qz1ac9.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1963 Qz969 Qz39b Qz18a Qz479.
Theorem empty_success_call_index {F}(s t:state 64 F) child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record ev ->w2n child+280<=w2n ev ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(incorporate_success_call,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (FloorEv & Limit & _) Gap LogFit TabFit Logs Table
((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite Keys.
+ intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;
try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
End Qz1ac9.

Module Qz1aca.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb.
Import Qz1ac9 Qz1709 Qz120d Qz120c Qz47d Qz39b Qz969 Qz11f1 Qz120b.
Definition unchanged_access_tables {F}(s:state 64 F) child:=
snapshot_covers(memory s)child 168 264 /\ snapshot_covers(memory s)child 176 272.
Definition empty_merge_collections {F}(s:state 64 F) (child parent:word 64):=
w2n child+280<=w2n parent /\ exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory s) /\holds(empty_collection child 136 tab 24)(memory s).
End Qz1aca.

Module Qz1acb.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1963 Qz969 Qz39b Qz18a Qz479.
Import Qz1ac8 Qz1216 Qz1ac7 Qz1709 Qz1aca.
Lemma unchanged_rollback_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->unchanged_access_tables s child ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(rollback_child_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch (Ac & St) V Run;destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch Ac St Run W)as(_ & Cells & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma empty_success_valid {F}(s t:state 64 F) ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "child")child ->empty_merge_collections s child ev ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(incorporate_success_call,s)=(None,t) ->
valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) Ev Ch (Gap & logs & tab & LogFit & TabFit & Logs & Table) V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(empty_child_success_state en z ev child logs tab rv (proj1 M) Ev eq_refl ltac:(lia) Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,outside_refund ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(valid_return_buffer_frame s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz1acb.

Module Qz1acc.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz11f3 Qz485 Qz18a Qzde9.
Import alignment.
Import Qz11f9 Qz11f8 Qz11d3 Qz1192 Qzd6c Qzedb Qz11f6 Qzef9 Qz2e4.
Import Qz11fc Qz11fa Qz3fa Qz39b Qz9fd.
Import Qz1211 Qz1212 Qz120c Qz29f.
Import Qz3fb Qz1214 Qz1215 Qz7e Qz3c Qza8 Qz95e.
Import Qz1216 Qz1197 Qz113c Qz1210 Qz11f4 Qz1213 Qz11f2.
Lemma returning_retdata_memory_fields {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i [->|[->| ->]];apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,buffer_offset i ->forall j,List.In j [144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i [->|[->| ->]] j [<-|[<-|[<-|[]]]] E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with |- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)) ->goal)end.
{ intros(Key & Fields);exact(conj Fields(buffer_fields_transfer s t ev Key Fields)). }
apply Enough;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct Ix as(((hp & old & fresh & warm & Ptr & Al & Hi & _) & _) & _).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n heap_limit)with scratchStart in Span;lia|exact(Away i I)].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & _).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);lia) Run W)as(_ & Keys & _ & Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End Qz1acc.

Module Qz1acd.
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
Import Qz51 Qz152 Qz2e4 Qzdff Qz113c Qzedf Qz843 Qzede.
Import Qz487 Qz47f Qz2be Qz120c Qz120d Qz961 Qz7 Qz11f8 Qzef9 Qz485.
Import Qzed7 Qz1197 Qz1acc Qz1ac7 Qz1216.
Lemma push_memory_fields {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,buffer_offset i ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;unfold buffer_offset in I;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 6) (function_body guestFn_stack_push) _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
enough(Fields:forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i)by exact(conj Fields(buffer_fields_transfer s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_memory_fields {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_memory_fields en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem message_result_memory_fields {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_retdata_memory_fields s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields & SetBuffer).
enough(Pushed:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell u ev i) /\(placed_frame_buffer u ev ->placed_frame_buffer t ev)).
{ destruct Pushed as(Fields & Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_memory_fields u t _ ev rec r Mu Fr (proj1 Iu));eassumption.
Qed.
End Qz1acd.

Module Qz1ace.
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
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Definition active_warm_driver(s:state 64 F):Prop:=exists ev rec a b,
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma active_warm_frame(s t:state 64 F):state_frame t=state_frame s ->active_warm_driver s ->active_warm_driver t.
Proof.
intros Eq(ev & rec & a & b & Fr & Lo & Gap & L);exists ev,rec,a,b;
exact(conj Fr(conj Lo(conj Gap(linked_frame_transfer s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma active_warm_rows(s:state 64 F)child:active_child s child ->active_warm_driver s ->nested_child_rows s child.
Proof.
intros Active(ev & rec & a & b & Fr & Lo & Gap & Stack & Tables & (hp & Rows) & Links).
pose proof(proj1 Stack)as E;unfold active_child in E,Active;rewrite Active in E;injection E as <-.
exists hp,a,b;split;[destruct Fr as(_ & Max & _);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition warm_dispatch_case (s:state 64 F)(op:word 8):Prop:=linked_opcode_case s op \/opcode_effect_check stack_effect 3(w2w op)=true.


End ActiveDriver.
End Qz1ace.

Module Qz1acf.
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
Import Qzf3a Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qzf43 Qz11aa Qz11a8 Qzedc Qz7f.
Import Qz11ab Qz11ad.
Import Qz11af Qz4b.
Import Qz11b0.
Import Qz1ace Qzf25 Qzf23 Qz9d3 Qzf38 Qzf36 Qzf1e.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Definition warm_buffer_live (x:state 64 F):=W x /\active_buffered_frame x.
Lemma warm_buffer_frame (x y:state 64 F):state_frame y=state_frame x ->warm_buffer_live x ->warm_buffer_live y.
Proof.
intros E (A & B);exact(conj(active_warm_frame bs pl rows n bo arr tx log builder msg fence first x y E A)
(active_buffer_transfer x y E B)).
Qed.


End Combined.
End Qz1acf.

Module Qz1ad0.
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
Import Qzf41 Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qzf43 Qz11aa Qz11a8 Qzedc Qz7f.
Import Qz11ab Qz11ad.
Import Qz11af Qz4b.
Import Qz11b0.
Import Qz1ace Qzf25 Qzf23 Qz9d3 Qzf38 Qzf36 Qzf1e.
Import Qz1acf Qz1207 Qz1205 Qz11d3 Qz1206 Qzf3a Qzf3f.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB := (@warm_buffer_live F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 F=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).
Definition joint_live (x:state 64 F):=Ix x /\WB x.
Lemma joint_frame (x y:state 64 F):state_frame y=state_frame x ->joint_live x ->joint_live y.
Proof.
intros E (I & B);split;[exact(indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|
exact(warm_buffer_frame bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.


End Joint.
End Qz1ad0.

Module Qz1ad1.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Lemma scratch_child_access_rows {F}(s:state 64 F)hp msg child other:
linked_access_group s hp msg other ->frame_record child ->w2n hp<=w2n heap_limit ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists a b,child_access_rows s hp child a b.
Proof.
intros G Fr Limit A B;destruct(linked_access_snapshot s hp msg child other G A B)as(a & b & Pa & Pb & Wa & Wb & Ra & Rb & Apart).
destruct Fr as(Low & _);change(w2n heap_limit<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(older_instance_apart_child s hp a child(proj1 Ra)ltac:(lia))(older_instance_apart_child s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End Qz1ad1.

Module Qz1ad2.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
(* Only the two warm handles are needed.  The runtime group determines
   the actual instances even if the linked witnesses use a different bound. *)
Definition warm_link_at {F}(s:state 64 F)msg off:=
exists hp r,gas_cell s msg off=Word(table_address r) /\truncate_row s hp r.
Lemma warm_link_instance {F}(s:state 64 F)msg off hp r:
warm_link_at s msg off ->gas_cell s msg off=Word(table_address r) ->
reusable_instance_ready s hp r ->linked_or_empty s r.
Proof.
intros(top & a & WordA & Ready & Linked) WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(reusable_address_unique s hp top r a R Ready E);exact Linked.
Qed.
Lemma warm_links_root_memory {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
frame_record ev ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & Unique & _).
assert(Access:linked_access_group s hp msg (old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(warm_link_instance s msg 152 hp a A (proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+ apply(warm_link_instance s msg 160 hp b B (proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+ eexists;exact(conj Group Unique). }
destruct(scratch_child_access_rows s hp msg ev _ Access Fr Limit (proj1 Links)(proj2 Links))as(a & b & Pair).
exists a,b;exact(conj Tables(conj (ex_intro _ hp Pair) Links)).
Qed.
End Qz1ad2.

Module Qz1ad3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qz170d Qz1ad2 Qz1ad0 Qz11a8 Qz1197 Qz113c Qzd91.
(* At rollback the parent is active again. The child supplies the rows
   to truncate. The parent's links need only agree with the message. *)
Theorem rollback_parent_joint {F}(s t:state 64 F)child floor account storage parent previous k bs pl rows n bo arr tx log builder msg fence first:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->buffered_stack s parent previous ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(rollback_child_call,s)=(None,t) ->source_work statement_steps rollback_child_call s=Some k ->
k<=2+paired_access_quote(memory s)child /\joint_live bs pl rows n bo arr tx log builder msg fence first t /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
(forall v,frame_record v ->child_message_links s v msg ->child_message_links t v msg).
Proof.
intros M Ch (Low & Roof & _) Access Links Fp Prev Gap Parent (Stack & Buffer) Ix E W.
destruct(lookup_layout_exists s bs pl rows n bo arr tx log builder msg fence first Ix)
as(hp & old & fresh & warm & Layout & ((_ & Cache & Idx) & Order)).
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(rollback_warm_members s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(changed_rollback_call s t child hp account storage k M Ch ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>rollback_call_globals s t None key(proj1 M) E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(rollback_lookup_layout s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
destruct(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh [account;storage] Layout H Ptr (N.le_refl _) Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(High:forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
{ intros addr Above;apply Write;intros[In|In];[apply(truncate_cells_below s hp account AR)in In|apply(truncate_cells_below s hp storage SR)in In];lia. }
assert(Fields:forall i,i<=272 ->gas_cell t parent i=gas_cell s parent i).
{ intros i Small;unfold gas_cell;apply High;destruct Fp as(Base & Fit & _).
change(w2n parent+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(St:startup_stack t parent previous).
{ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
assert(Bt:placed_frame_buffer t parent).
{ apply(buffer_fields_transfer s t parent (Keys _));[intros i I;apply Fields;unfold buffer_offset in I;lia|exact Buffer]. }
assert(Pt:child_message_links t parent msg).
{ destruct Parent as(PA & PK);unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;unfold gas_cell in Fields;rewrite Fields by lia;assumption. }
assert(T:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,[account;storage];exact New).
destruct Links as(AA & AK).
assert(LA:warm_link_at t msg 152).
{ exists hp,account;split;[rewrite load_cell_word,Slots by lia;now rewrite A,AA|exact AT]. }
assert(LK:warm_link_at t msg 160).
{ exists hp,storage;split;[rewrite load_cell_word,Slots by lia;now rewrite B,AK|exact ST]. }
destruct(warm_links_root_memory t parent bs pl rows n bo arr tx log builder msg fence first T Fp Pt LA LK)as(a & b & G).
split;[exact Price|split].
2:{ split;[exact High|].
intros v (Base & Fit & _) (Va & Vk).
change(w2n v+280<=2965299200)in Fit.
unfold child_message_links;rewrite !Slots by lia.
split;unfold load_table in *;rewrite High by
(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);assumption. }
split;[split;[exact(conj T(conj Ct It))|unfold ordered_message_handles in *;now rewrite !Slots by lia]|split].
- exists parent,previous,a,b;exact(conj Fp(conj Prev(conj Gap(conj St G)))).
- exists parent,previous;exact(conj Fp(conj Gap(conj St Bt))).
Qed.
Import Qzf4f.
(* The parent has already been selected. Only the child's two links
   must survive that switch, not a second copy of the table invariant. *)
End Qz1ad3.

Module Qz1ad4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qz170d Qz1ad2 Qz1ad0 Qz11a8 Qz1197 Qz113c Qzd91.
Import Qz1ad3 Qz1216 Qze1d.
(* Use the memory view supplied at finish_dispatch. The live frame at
   the iteration head is the child, while the call runs on the parent. *)
Theorem switched_access_rollback {F}(s u z:state 64 F) child parent previous k bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,z) ->source_work statement_steps rollback_child_call u=Some k ->
k<=2+paired_access_quote(memory u)child /\joint_live bs pl rows n bo arr tx log builder msg fence first z /\
indexed_stack_state z parent previous bs pl rows n bo arr tx log builder msg fence first /\
valid_return_buffer z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory z a=memory s a) /\
(forall v,frame_record v ->child_message_links s v msg ->child_message_links z v msg).
Proof.
intros (_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap Parent M Name Active Buf Valid View Call W.
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:child_access_rows u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(child_message_links_frame s u child msg Mem Links)as Lu.
destruct(rollback_parent_joint u z child floor a b parent previous k bs pl rows n bo arr tx log builder msg fence first
M Name Fc Ru Lu Fp Low Gap (child_message_links_frame s u parent msg Mem Parent)
(conj (proj1 Active) Buf) (proj2 Active) Call W)as(Price & Joint & High & Frames).
destruct(changed_rollback_valid_index u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Price|split;[exact Joint|split;[exact Post|split;[exact Vz|split]]]].
- intros addr Hi;rewrite High by exact Hi;now rewrite Mem.
- intros v Fr L;exact(Frames v Fr (child_message_links_frame s u v msg Mem L)).
Qed.
End Qz1ad4.

Module Qz1ad5.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Definition parent_memory_preserved {F}(s t:state 64 F)ev:=
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev).
Lemma parent_memory_trans {F}(s u t:state 64 F)ev:parent_memory_preserved s u ev ->parent_memory_preserved u t ev ->parent_memory_preserved s t ev.
Proof. intros(A & P)(B & Q);split;[intros i I;now rewrite(B i I),(A i I)|auto]. Qed.
Lemma accounting_parent_memory {F}(s t:state 64 F)ev r:
mapped s ->active_child s ev ->evaluate(failed_accounting,s)=(r,t) ->parent_memory_preserved s t ev.
Proof.
intros M Ev E;assert(Fields:forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply(failed_accounting_frame s t ev r (proj1 M) Ev E);intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[->|[->| ->]],J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
split;[exact Fields|apply(buffer_fields_transfer s t ev);[apply(failed_accounting_key s t r _ (proj1 M) E)|exact Fields]].
Qed.
Theorem message_arm_parent_memory {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_arm \/p=returned_message_arm) ->mapped s ->frame_record ev ->
(forall f u,(f=rollback_child_call \/f=incorporate_success_call) ->evaluate(f,s)=(None,u) ->
indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer u ev bs pl rows n bo arr tx log builder msg fence first /\parent_memory_preserved s u ev) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->parent_memory_preserved s t ev.
Proof.
intros Which M Fr Prefix Run Flow;destruct Which as[->| ->].
- rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(Prefix _ _ (or_introl eq_refl) Roll)as(Ia & Va & Pa);pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c ev rec None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None ev _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
apply(parent_memory_trans s a t ev Pa);apply(parent_memory_trans a c t ev(accounting_parent_memory a c ev None Ma (proj1(proj1 Ia)) Account)).
exact(message_result_memory_fields c t failed_message_result ev rec r _ _ _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl)(mapped_preserved _ _ _ _ Account Ma) Fr Ic Vc End Flow).
- destruct(cleanup_step_then incorporate_success_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Merge & End).
destruct(Prefix _ _ (or_intror eq_refl) Merge)as(Ia & Va & Pa);apply(parent_memory_trans s a t ev Pa).
exact(message_result_memory_fields a t cleanup_result ev rec r _ _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl)(mapped_preserved _ _ _ _ Merge M) Fr Ia Va End Flow).
Qed.
End Qz1ad5.

Module Qz1ad6.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Lemma switched_parent_links {F}(s u:state 64 F) parent previous bs pl rows n bo arr tx log builder msg fence first:
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
frame_record parent ->child_message_links s parent msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
exists a b,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros (_ & (ev & rec & a & b & _ & _ & _ & _ & G) & _) Fr Links Active View.
destruct(linked_memory_shared_child s _ _ _ _ _ _ _ _ _ _ _ _ ev parent a b G Fr Links)
as(_ & (floor & A & B & Wa & Wb & Ra & Rb & Sep) & _).
assert(Mem:memory u=memory s)by exact(f_equal (fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
exists a,b;split;[exact(proj1(proj1(proj2 Active)))|split;[|exact(child_message_links_frame s u parent msg Mem Links)]].
exists floor;unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u floor a Mem Dom Byte Ra)(conj(truncate_row_data s u floor b Mem Dom Byte Rb)Sep)))))).
Qed.
End Qz1ad6.

Module Qz1ad7.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb.

Import Qz152 Qz2cd Qz2d4 Qz4c.
Import Qz476 Qz478 Qz7e Qz1a3.
Import Qze5 Qz46 Qza8 Qz39b Qz969 Qz479.
Import Qz1961 Qz1962.
Import Qz18a Qz2ff Qz47c Qz2e4 Qz95c Qz953 ProtectedGlobal Qz2f5 Qz352 Qzd8a Qz1709 Qz47f Qz2bc Qz2b2.





Import Qz2a5.
Lemma success_layout_key {F}(s t:state 64 F)r key:
List.In key(map strlit ["bs";"ts";"ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->
code s=guest_table ->evaluate(incorporate_success_call,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intro In;apply(full_globals_sound key _ (preserves_key_sound key 12) incorporate_success_call).
repeat destruct In as[<-|In];try contradiction;vm_compute;reflexivity.
Qed.
End Qz1ad7.

Module Qz1ad8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Import Qz4b Qz657 Qz2bc Qz162 Qz17 Qzc Qz10 Qz18a Qz7f Qz7e.
Import alignment.
Import finite_map.
Open Scope N_scope.
Definition success_heap_helpers:=map strlit ["incorporate_child_on_error";"memcpy";"lst_push";"log_append";"htab_item";"htab_find_leaf";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";"htab_union_into";"incorporate_child_on_success"].
Definition success_heap_table:=fold_left add_arena_routine success_heap_helpers allocator_only.
Example success_heap_checked:arena_check success_heap_table incorporate_success_call=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz71.
Lemma checked_success_heap_growth {F} p (s t:state 64 F)hp r:
arena_check success_heap_table p=true ->
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->evaluate(p,s)=(r,t) ->successful r ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit.
Proof.
intros Checked M Ptr Al Limit E Good.
assert(Frontier:@credit_effect(allocated_through(w2n hp))F p).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) success_heap_helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F p).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) success_heap_helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t r M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Good)as(stop & End & Span).
destruct(Alignment s t r M (ex_intro _ hp(conj Ptr Al)) E Good)as(w & W & Alw);rewrite End in W;injection W as <-.
exists stop;auto.
Qed.

Lemma success_heap_growth {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->evaluate(incorporate_success_call,s)=(None,t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit.
Proof. intros M H A L E;exact(checked_success_heap_growth _ s t hp None success_heap_checked M H A L E Logic.I). Qed.
End Qz1ad8.

Module Qz1ad9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Definition success_parent_fields:list N:=[8;16;24;32;40;144;216;232].
Definition success_layout_cells bs tx msg items parent a:=
lookup_layout_cell bs tx msg items a \/exists i,List.In i success_parent_fields /\a=(parent+n2w i)%w.
Lemma success_layout_away {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->frame_record parent ->
forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w.
Proof.
intros Layout(Floor & Roof & _) a [I|(i & In & ->)];change(w2n parent+280<=2965299200)in Roof.
- pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a I)as Low.
pose proof Layout as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
split;[apply below_refund;[change(dimword 64)with 18446744073709551616;lia|lia]|].
intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold success_parent_fields in In;split.
+ intros j J E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;repeat destruct J as[<-|J];try contradiction;discriminate E.
+ intro E;apply WORD_EQ_ADD_LCANCEL in E;repeat destruct In as[<-|In];try contradiction;discriminate E.
Qed.
End Qz1ad9.

Module Qz1ada.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz10a7 Qz95b Qz4b.
Definition log_vector_cells (l data:word 64) cap:footprint:=fun a=>
(exists i,List.In i [0;8;16] /\a=(l+n2w i)%w) \/
(w2n data<=w2n a /\w2n a<w2n data+8*cap).
End Qz1ada.

Module Qz1adb.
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
Import Qz95b Qza18 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c.
Import Qz10a8 Qz63 Qz3c Qz10a7 Qz39b.
Theorem appended_log_header {F}(s t:state 64 F)ev entry l data hp count cap rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n l ->
0<cap ->count<=cap ->w2n data+8*cap<=w2n l ->w2n l+24<=dimword 64 ->16*cap<dimword 64 ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->gas_cell s ev 88=panSem.Word l ->
vector_words s l data count cap ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
vector_words t l base (count+1) capacity /\count+1<=capacity /\w2n base+8*capacity<=w2n l /\
gas_cell t base (count*8)=panSem.Word entry /\(spare=false ->w2n hp+16*cap<=w2n heap_limit).
Proof.
intros M H Limit Floor Pos Fit Old Room Size E Lg List Words Run;cbn zeta.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return slot),z))in Call.
destruct(pushed_log_header s z l data hp count cap slot M H Limit Size Fit Words Call)as(-> & Header & Span).
set(base:=if count<?cap then data else hp)in *;set(capacity:=if count<?cap then cap else 2*cap)in *.
set(ptr:=(base+n2w count*n2w 8)%w)in *.
assert(Bounds:count+1<=capacity /\w2n base+8*capacity<=w2n l).
{ unfold base,capacity;destruct(count<?cap)eqn:Small;[apply N.ltb_lt in Small;lia|specialize(Span eq_refl);lia]. }
assert(Addr:w2n ptr=w2n base+count*8)by(unfold ptr;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?st0)=_=>assert(S:has_word st0(strlit "slot")ptr)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word st0(strlit "log")entry)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & Stored & Frame).
split;[|split;[exact(proj1 Bounds)|split;[exact(proj2 Bounds)|]]].
- destruct Header as(B & N & Cap);unfold vector_words,gas_cell;change(memory u (l+n2w 0)%w=panSem.Word base /\memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)) /\memory u(l+n2w 16)%w=panSem.Word(n2w capacity)).
rewrite !Frame;[auto| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- split;[unfold gas_cell;change(memory u (base+n2w(count*8))%w=panSem.Word entry);rewrite <-word_mul_n2w;exact Stored|exact Span].
Qed.
End Qz1adb.

Module Qz1adc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz4b.
Import Qz1ada Qz1adb Qz10a8 Qz10a7 Qz95b.
Definition owned_merge_log {F}(s:state 64 F)parent (P:footprint):=
exists l data count cap,gas_cell s parent 88=panSem.Word l /\vector_words s l data count cap /\
scratchStart<=w2n l /\w2n l+24<=w2n parent /\0<cap /\count<=cap /\w2n data+8*cap<=w2n l /\
disjoint_cells P (log_vector_cells l data cap).
Theorem append_owned_log {F}(s t:state 64 F)parent entry cursor rv (P:footprint):
mapped s ->frame_record parent ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n cursor \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
owned_merge_log s parent P ->has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP (l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep) E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read [A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read [Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(log_append_after_slot s t parent entry l rv P (proj1 M) E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold gas_cell;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read [Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.
End Qz1adc.

Module Qz1add.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Import Qz4b Qz657 Qz2bc Qz162 Qz17 Qzc Qz10 Qz18a Qz7f Qz7e.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qz31f Qz5da Qz5dc Qz78e Qz431 Qz2f4 Qz319 Qz316 Qz7e Qz19d Qz2b8 Qz40a.
Definition collection_body_mark (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")
|Dec k _ _ (Dec j _ _ _)=> (bool_decide(k=strlit "klen") && bool_decide(j=strlit "stride")) || (bool_decide(k=strlit "cap") && bool_decide(j=strlit "i"))
|_=>false end.
Example collection_observers:
collection_body_mark(function_body guestFn_log_append)=true /\collection_body_mark(function_body guestFn_htab_set)=true /\collection_body_mark(function_body guestFn_htab_union_into)=true /\
forallb(excluded_entry collection_body_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_success_cursor {F}(s u:state 64 F) p hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call s p u ->collection_body_mark p=true ->
exists cursor,heap_ptr_at u cursor /\w2n hp<=w2n cursor<=w2n heap_limit.
Proof.
intros M Ptr Limit At Mark.
refine(runtime_heap_floor incorporate_success_call s (w2n hp) (proj1 M) _ collection_body_mark (proj2(proj2(proj2 collection_observers))) eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) p u At Mark).
intros q z args Site Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) incorporate_success_call s q z (proj1 M) eq_refl Site)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
End Qz1add.

Module Qz1ade.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz4b.
Import Qz1ada Qz1adb Qz10a8 Qz10a7 Qz95b.
Import Qz1adc Qz1add Qz172 Qz461 Qz465 Qz45f Qz460 Qz51 Qz45b Qz482 Qz484 Qz481 Qz953 Qz2f5 Qz352 ProtectedGlobal Qz1a3.
Lemma owned_log_memory {F}(s t:state 64 F)parent P:memory t=memory s ->owned_merge_log s parent P ->owned_merge_log t parent P.
Proof. intro Same;unfold owned_merge_log,vector_words,gas_cell;now rewrite Same. Qed.
Theorem returned_log_traversal {F}(start s t:state 64 F)parent hp (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->
evaluate(log_while,s)=(None,t) ->owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>owned_merge_log u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data (Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(owned_log_memory x y parent P Mem Owned)|now rewrite Mem]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At (conj Initial (fun _ _=>eq_refl)) Run Logic.I).
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site (Owned & Keep) Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(append_owned_log en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz1ade.

Module Qz1adf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz10a7 Qz95b Qz4b.
Import Qz1ada Qz965 Qz2af Qzedb.
Import Qz10a8 Qz1adc.
Definition parent_log_cells bs tx msg items parent:footprint:=fun a=>
success_layout_cells bs tx msg items parent a \/a=(parent+n2w 88)%w.
Lemma parent_log_band {F}(start:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent:
runtime_lookup_layout start bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->frame_record parent ->
forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->w2n a+8<=w2n hp \/w2n parent<=w2n a.
Proof.
intros Layout (_ & Roof & _) a [[Low|(i & In & ->)]| ->];[left;exact(lookup_layout_below start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Low)| |];
right;change(w2n parent+280<=2965299200)in Roof.
- assert(i<=232)by(unfold success_parent_fields in In;repeat destruct In as[<-|In];try contradiction;lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma repayment_keeps_owned_log {F}(s t:state 64 F)parent P:frame_record parent ->
(forall a,outside_refund parent a ->memory t a=memory s a) ->
owned_merge_log s parent P ->owned_merge_log t parent P.
Proof.
intros (_ & Roof & _) Keep (l & data & count & cap & Pub & (B & N & C) & Floor & Head & Rest).
change(w2n parent+280<=2965299200)in Roof;assert(Big:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Fields:forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i).
{ intros i In;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
exists l,data,count,cap;split.
- unfold gas_cell;rewrite Keep;[exact Pub|intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate].
- split;[unfold vector_words;rewrite !Fields by(cbn;auto);auto|tauto].
Qed.
End Qz1adf.

Module Qz1ae0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qzdb Qzd9 Qz172 Qz8c Qzda Qz7 Qza8 Qz4d Qz4c Qz17 Qz107.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz662 Qz31 Qz3e Qz1b Qz465.
Definition union_test:exp 64:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "cap")).
Theorem singleton_union_iteration {F}(s t:state 64 F) src dst rv:
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists x y:state 64 F,memory x=memory s /\code x=code s /\memaddrs x=memaddrs s /\has_word x(strlit "dst")dst /\
evaluate(item_binding,x)=(None,y) /\memory t=memory y.
Proof.
intros Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While union_test item_binding)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:has_word entry(strlit "cap")(n2w 1))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval entry union_test=Some(ValWord(n2w 1)))by(unfold union_test;cbn[eval];rewrite J,C;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord bool_decide]in Run.
destruct(clock entry=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(item_binding,dec_clock entry))as[[r|]y]eqn:Row.
- pose proof(byte_flow_sound item_binding eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
- pose proof(nested_stride_sound(strlit "i")item_binding 1 eq_refl(dec_clock entry)(n2w 0) J)as Next;rewrite Row in Next.
assert(Cy:has_word y(strlit "cap")(n2w 1))by(unfold has_word;rewrite(framed_sound(strlit "cap")item_binding eq_refl _ _ _ Row Logic.I);exact C).
assert(Gy:eval y union_test=Some(ValWord(n2w 0)))by(unfold union_test;cbn[eval];rewrite Next,Cy;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Gy in Run;cbn iota in Run.
apply return_zero_state in Run;subst last.
exists (dec_clock entry),y;repeat split;try reflexivity;try exact Row.
unfold entry,has_word;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst.
Qed.
End Qz1ae0.

Module Qz1ae1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qzdb Qzd9 Qz172 Qz8c Qzda Qz7 Qza8 Qz4d Qz4c Qz17 Qz107.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz662 Qz31 Qz3e Qz1b Qz465.
Import Qz1ae0 Qz3c Qz654 Qz5f7 Qz660 Qz37d.
Import Parameters.
Definition item_set_effect {F}(s t:state 64 F)dst:Prop:=
memory t=memory s \/ exists (en fin:state 64 F) key value rv,
mapped en /\memory en=memory s /\has_word en(strlit "t")dst /\has_word en(strlit "key")key /\
has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\memory t=memory fin.
Lemma item_set_effect_memory {F}(s t x y:state 64 F)dst:
memory s=memory x ->memory t=memory y ->item_set_effect x y dst ->item_set_effect s t dst.
Proof. intros A B;unfold item_set_effect;now rewrite A,B. Qed.
Lemma item_write_effect {F}(s t:state 64 F)dst:
mapped s ->has_word s(strlit "dst")dst ->evaluate(union_write_site,s)=(None,t) ->item_set_effect s t dst.
Proof.
intros M Dst Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & T & K & V).
cbn[union_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "dst"))=Some(ValWord dst))in Dst;rewrite Dst in Args.
destruct(eval s(RField 1(Var Local(strlit "s"))));[|discriminate Args].
destruct(eval s(RField 2(Var Local(strlit "s"))));[injection Args as <-|discriminate Args].
right;exists (set_locals ls(dec_clock s)),z,key,val,rv;split;[exact M|split;[reflexivity|split;[exact T|split;[exact K|split;[exact V|split;[exact Exec|reflexivity]]]]]].
Qed.
Theorem union_item_effect {F}(x y:state 64 F)dst:
mapped x ->has_word x(strlit "dst")dst ->evaluate(item_binding,x)=(None,y) ->item_set_effect x y dst.
Proof.
intros M D Body.
rewrite binding_shape in Body;destruct(normal_bind _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & item & z & u & Args & Look & Exec & Tail & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_item).
assert(Mz:memory z=memory x).
{ extensionality a;exact(read_table_keeps_cell (function_body guestFn_htab_item) (set_locals ls(dec_clock x)) z _ a (proj1 M) eq_refl (f_equal fst table_reader_effects) Exec). }
set(en:=set_var(strlit "s")item(set_locals(locals x)z))in Tail.
rewrite item_shape in Tail;destruct(seq_done _ _ _ _ Tail)as(mid & Guard & Advance).
pose proof(proj1(assignments_keep_memory item_advance eq_refl _ _ Advance))as Same.
apply(item_set_effect_memory x _ en mid dst);[exact(eq_sym Mz)|exact Same|].
rewrite guard_shape,evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval en item_guard)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Zero;cbn[negb]in Guard.
- rewrite evaluate_eqn in Guard;injection Guard as <-;left;reflexivity.
- apply(item_write_effect en mid dst);[exact(mapped_preserved _ _ _ _ Exec M)| |exact Guard].
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D.
Qed.
Theorem singleton_union_effect {F}(s t:state 64 F)src dst rv:
mapped s ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 1) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->item_set_effect s t dst.
Proof.
intros M Src Dst One Run.
destruct(singleton_union_iteration s t src dst rv Src Dst One Run)as(x & y & Mx & Cx & Ax & D & Body & End).
apply(item_set_effect_memory s t x y dst (eq_sym Mx) End);apply(union_item_effect x y dst);[split;[exact(eq_trans Cx(proj1 M))|exact(eq_trans Ax(proj2 M))]|exact D|exact Body].
Qed.
End Qz1ae1.

Module Qz1ae2.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1abc Qz1abb Qz1ab4 Qz559 Qz2e4 Qze5.
Import alignment.
Import Qz1abd Qz1ab5.
Theorem fresh_deletion_populated {F}(s t:state 64 F)parent tab key value ret:
mapped s ->frame_record parent ->fresh_scratch_deletion s tab parent ->has_word s(strlit "t")tab ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
apart_singleton t tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4.
Proof.
intros M Fr (keys & nodes & ord & Layout & Cells) T K V Run.
exists keys,nodes,ord;split;[exact Layout|].
assert(Ftab:frame_record tab).
{ pose proof(returned_set_table_aligned s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(deletion_header_words keys nodes ord) ->leaf_table_slot s tab i w).
{ intros i w Small Div In;exact(conj(scalar_frame_access s tab i M Ftab ltac:(lia) Div)(Cells i w In)). }
apply(empty_setter_apart_singleton s t tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4 (panSem.Word value) ret M T V);try exact Run.
{ apply Cells;cbn;auto 12. }
{ intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
destruct(reverse_array_separation _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & Kroom & _).
unfold apart_insertion_layout;repeat first[exact Ranges|exact Apart|solve[apply Slots;try reflexivity;cbn;auto 12]|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End Qz1ae2.

Module Qz1ae3.
Import Qz15a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1abc Qz1abb Qz1ab4 Qz559 Qz2e4 Qze5.
Import alignment.
Import Qz1abd Qz1ab5.
Import Qz1ae1.
Definition singleton_deletion_layout {F}(s:state 64 F)tab parent:=
exists keys nodes ord,scratch_table_order tab keys nodes ord parent 24 4 /\
apart_singleton s tab (n2w 1) 20 24 keys nodes ord (n2w 0) 4.
Lemma singleton_deletion_layout_memory {F}(s t:state 64 F)tab parent:
memaddrs t=memaddrs s ->memory t=memory s ->singleton_deletion_layout s tab parent ->singleton_deletion_layout t tab parent.
Proof.
intros Dom Mem;unfold singleton_deletion_layout,apart_singleton,apart_insertion_layout,node_header,valid_field,node_link,leaf_table_slot,gas_cell;now rewrite Dom,Mem.
Qed.
Import Qz1ae2.
Theorem fresh_union_item_post {F}(s t:state 64 F) tab parent (P:footprint):
mapped t ->frame_record parent ->fresh_scratch_deletion s tab parent ->item_set_effect s t tab ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
(fresh_scratch_deletion t tab parent \/singleton_deletion_layout t tab parent) /\
forall a,P a ->memory t a=memory s a.
Proof.
intros Mt Fr Fresh [Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)] Region.
- split;[left;unfold fresh_scratch_deletion,gas_cell;now rewrite Mem|now rewrite Mem].
- assert(Fen:fresh_scratch_deletion en tab parent)by(unfold fresh_scratch_deletion,gas_cell;rewrite Mem;exact Fresh).
pose proof(mapped_preserved _ _ _ _ Run Map)as Mf.
split;[right;eapply(singleton_deletion_layout_memory fin t);[exact(eq_trans(proj2 Mt)(eq_sym(proj2 Mf)))|exact Out|exact(fresh_deletion_populated en fin parent tab key value rv Map Fr Fen T K V Run)]|].
destruct(fresh_deletion_union_set en fin parent tab key value rv P Map Fr Fen T K V Run Region)as(W & Sep & Write).
intros a A;rewrite Out,<-Mem;exact(Write a (Sep a A)).
Qed.
End Qz1ae3.

Module Qz1ae4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qzdb Qzd9 Qz172 Qz8c Qzda Qz7 Qza8 Qz4d Qz4c Qz17 Qz107.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Import Qz662 Qz31 Qz3e Qz1b Qz465.
Import Qz1ae0 Qz1ae1 Qz2 Qz6.
Inductive union_rounds {F}(dst:word 64):nat->state 64 F->state 64 F->Prop:=
| rounds_done (s t:state 64 F):memory t=memory s ->union_rounds dst O s t
| rounds_more n (s u t:state 64 F):mapped u ->item_set_effect s u dst ->union_rounds dst n u t ->union_rounds dst (S n) s t.
Lemma rounds_memory {F} dst n (s t x y:state 64 F):union_rounds dst n s t ->
memory x=memory s ->memory y=memory t ->union_rounds dst n x y.
Proof.
intros Path;revert x y;induction Path as[s t Same|n s u t Mu Step Tail IH];intros x y A B.
- constructor;rewrite B,Same,A;reflexivity.
- econstructor;[exact Mu|apply(item_set_effect_memory x u s u dst A eq_refl Step)|apply(IH u y eq_refl B)].
Qed.
Lemma counted_union_while {F}(s t:state 64 F) dst i cap:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "i")i ->has_word s(strlit "cap")cap ->
evaluate(While union_test item_binding,s)=(None,t) ->
union_rounds dst (N.to_nat(signed_index cap-signed_index i)) s t.
Proof.
remember(signed_index cap-signed_index i)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i -> M D J C Run.
assert(G:eval st union_test=Some(ValWord(if Z.ltb(Zs i)(Zs cap) then n2w 1 else n2w 0))).
{ unfold union_test;cbn[eval];rewrite J,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(Z.ltb_spec(Zs i)(Zs cap))as[Less|Ge].
- cbn[ValWord bool_decide]in Run;destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(item_binding,dec_clock st))as[[r|]u]eqn:Row.
+ pose proof(byte_flow_sound item_binding eq_refl _ _ _ Row)as Flow;destruct r;try contradiction;discriminate Run.
+ assert(Lt:signed_index i<signed_index cap)by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia).
pose proof(signed_index_step i 1 (signed_index cap) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate))as Step.
assert(Count:N.to_nat(signed_index cap-signed_index i)=S(N.to_nat(signed_index cap-signed_index(i+n2w 1)%w)))by lia.
rewrite Count;econstructor;[exact(mapped_preserved _ _ _ _ Row M)|exact(union_item_effect (dec_clock st) u dst M D Row)|].
apply(IH(signed_index cap-signed_index(i+n2w 1)%w)ltac:(lia) u (i+n2w 1)%w eq_refl (mapped_preserved _ _ _ _ Row M));try exact Run.
* unfold has_word;rewrite(framed_sound(strlit "dst")item_binding eq_refl _ _ _ Row Logic.I);exact D.
* pose proof(nested_stride_sound(strlit "i")item_binding 1 eq_refl(dec_clock st)i J)as Next;now rewrite Row in Next.
* unfold has_word;rewrite(framed_sound(strlit "cap")item_binding eq_refl _ _ _ Row Logic.I);exact C.
- injection Run as <-;replace(N.to_nat(signed_index cap-signed_index i))with O by(pose proof(signed_index_Z i);pose proof(signed_index_Z cap);lia);constructor;reflexivity.
Qed.
Theorem returned_union_rounds {F}(s t:state 64 F)src dst cap rv:
mapped s ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word cap ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
union_rounds dst (N.to_nat(log_visits cap)) s t.
Proof.
intros M Src Dst Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run end.
change(evaluate(Seq(While union_test item_binding)(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return rv),last))in Run.
assert(J:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(C:has_word entry(strlit "cap")cap)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ ltac:(intros a b v RunW;exact(byte_flow_sound (While union_test item_binding) eq_refl a b _ RunW)) Run)as(mid & Loop & End).
apply return_zero_state in End;subst last.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dst).
eapply(rounds_memory dst _ entry mid);[exact(counted_union_while entry mid dst (n2w 0)cap M D J C Loop)|reflexivity|reflexivity].
Qed.
End Qz1ae4.

Module Qz1ae5.
Import Qz15a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Import Qz544 Qz15c Qz196 Qz1ab2 Qz16e7 Qz4d0.
Import Qz1ab3 Qz16e6 Qz580 Qz67b Qz39b Qz63.
Import Parameters.
Import Qz1abc Qz1abb Qz1ab4 Qz559 Qz2e4 Qze5.
Import alignment.
Import Qz1abd Qz1ab5.
Import Qz1ae1.
Import Qz1ac0 Qz1ae3 Qz1ab7 Qz1ae4.
Lemma populated_item_frame {F}(s t:state 64 F) tab parent (P:footprint):
mapped s ->frame_record parent ->singleton_deletion_layout s tab parent ->item_set_effect s t tab ->
(forall a,P a ->outside_deletion parent a) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr State [Mem|(en & fin & key & value & rv & Map & Mem & T & K & V & Run & Out)] Region a A;[now rewrite Mem|].
destruct(singleton_deletion_layout_memory s en tab parent (eq_trans(proj2 Map)(eq_sym(proj2 M))) Mem State)as(keys & nodes & ord & Layout & Cells).
rewrite Out,<-Mem;exact(scratch_second_set en fin tab keys nodes ord parent key (panSem.Word value) rv Layout Fr Cells Map T K V Run a (Region a A)).
Qed.
Theorem two_deletion_union {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->frame_record parent ->fresh_scratch_deletion s dst parent ->
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->gas_cell s src 24=panSem.Word(n2w 2) ->
(forall a,P a ->outside_deletion parent a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Fresh Src Dst Count Region Run.
pose proof(returned_union_rounds s t src dst (n2w 2) rv M Src Dst Count Run)as Path.
change(union_rounds dst 2%nat s t)in Path.
inversion Path as[|n st u last Mu I1 Tail];subst.
inversion Tail as[|n st z last Mz I2 End];subst.
inversion End as[st last Mem|];subst.
destruct(fresh_union_item_post s u dst parent P Mu Fr Fresh I1 Region)as([Empty|Singleton] & Keep).
- intros a A;rewrite Mem,(proj2(fresh_union_item_post u z dst parent P Mz Fr Empty I2 Region) a A);exact(Keep a A).
- intros a A;rewrite Mem,(populated_item_frame u z dst parent P Mu Fr Singleton I2 Region a A);exact(Keep a A).
Qed.
Definition small_deletion_union {F}(s:state 64 F)dst src parent:=
(gas_cell s src 24=panSem.Word(n2w 1) /\
(fresh_scratch_deletion s dst parent \/singleton_deletion_layout s dst parent)) \/
(gas_cell s src 24=panSem.Word(n2w 2) /\fresh_scratch_deletion s dst parent).
Theorem small_deletion_union_frame {F}(s t:state 64 F)src dst parent rv(P:footprint):
mapped s ->frame_record parent ->small_deletion_union s dst src parent ->
has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->
(forall a,P a ->outside_deletion parent a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr [(One & [Fresh|Singleton])|(Two & Fresh)] Src Dst Band Run.
- exact(proj2(fresh_union_item_post s t dst parent P (mapped_preserved _ _ _ _ Run M) Fr Fresh (singleton_union_effect s t src dst rv M Src Dst One Run) Band)).
- exact(populated_item_frame s t dst parent P M Fr Singleton (singleton_union_effect s t src dst rv M Src Dst One Run) Band).
- exact(two_deletion_union s t src dst parent rv P M Fr Fresh Src Dst Two Band Run).
Qed.
End Qz1ae5.

Module Qz1ae6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz4b.
Import Qz1ada Qz1adb Qz10a8 Qz10a7 Qz95b.
Import Qz1adc Qz1add Qz172 Qz461 Qz465 Qz45f Qz460 Qz51 Qz45b Qz482 Qz484 Qz481 Qz953 Qz2f5 Qz352 ProtectedGlobal Qz1a3.
Import Qz7f Qzc Qz1ade Qz1adf Qzd9 Qz65e Qz95a Qz952 Qz47b Qz2a0 Qz8c Qz18a.
Import Parameters.
Import Qz1ae5 Qz1abc Qz1ac6 Qz1ab6.
Local Definition union_site:=match log_loop_tail with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Definition repayment_union_sites {F}(start:state 64 F)(P:footprint):=
forall en dst src,reached incorporate_success_call start (function_body guestFn_htab_union_into) en ->
has_word en(strlit "dst")dst ->has_word en(strlit "src")src ->
gas_cell en src 24=panSem.Word(n2w 0) \/framed_union_setters en dst P \/
(exists ceiling,frame_record ceiling /\small_deletion_union en dst src ceiling /\
forall a,P a ->w2n a+8<=scratchStart \/w2n ceiling<=w2n a) \/
(exists okeys onodes oord ocap size stride,deletion_ready en dst okeys onodes oord ocap size stride /\
forall a,P a ->w2n heap_limit<=w2n a /\table_apart a dst okeys onodes oord stride ocap).
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Theorem owned_log_repayment {F}(start s t:state 64 F)parent hp rv (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
(forall a,P a ->a<>(parent+n2w 96)%w) ->repayment_union_sites start P ->
reached incorporate_success_call start after_repayment s ->owned_merge_log s parent P ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Hi Band Pub Away Union At Own Run.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At Run)as(v1 & u1 & _ & A1 & B1 & Mt).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A1 B1)as(v2 & u2 & _ & A2 & B2 & M1).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A2 B2)as(v3 & u3 & _ & A3 & B3 & M2).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ A3 B3)as(v4 & u4 & _ & A4 & B4 & M3).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start (Seq log_while log_loop_tail)entry)in A4.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
destruct(returned_log_traversal start entry mid parent hp P M Fr Ev Hp Hi Band Pub ALoop Own Loop)as(_ & Keep).
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:Qz7e.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Words:forall a,P a ->memory fin a=memory en a).
{ destruct(Union en dst src AUbody D S)as[Empty|[Sets|[(ceiling & Record & Small & Region)|(okeys & onodes & oord & ocap & size & stride & Ready & Inside)]]].
- rewrite(empty_union_memory en fin src val S Empty Body);auto.
- exact(union_setters_frame en fin dst val P (path_mapped _ _ _ _ M AUbody) D Sets Body).
- exact(small_deletion_union_frame en fin src dst ceiling val P (path_mapped _ _ _ _ M AUbody) Record Small S D Region Body).
- intros a Pa;destruct(Inside a Pa)as(High & Ap).
destruct(deletion_union en fin dst okeys onodes oord ocap size stride val(path_mapped _ _ _ _ M AUbody) D Ready Body)as(_ & _ & Keep').
exact(Keep' a High Ap). }
intros a Read;rewrite Mt,M1,M2,M3;change(memory fin a=memory s a);rewrite(Words a Read);change(memory b a=memory s a);rewrite Cell by exact(Away a Read);exact(Keep a Read).
Qed.
End Qz1ae6.

Module Qz1ae7.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb.

Import Qz152 Qz2cd Qz2d4 Qz4c.
Import Qz476 Qz478 Qz7e Qz1a3.
Import Qze5 Qz46 Qza8 Qz39b Qz969 Qz479.
Import Qz1961 Qz1962.
Import Qz18a Qz2ff Qz47c Qz2e4 Qz95c Qz953 ProtectedGlobal Qz2f5 Qz352 Qzd8a Qz1709 Qz47f Qz2bc Qz2b2.
Import Qz162 Qz4b Qz1ae6 Qz1ade Qz1adf Qz1adc.
Theorem success_body_owned_log_frame {F}(s en z:state 64 F)parent child hp rv(P:footprint):
mapped s ->reached incorporate_success_call s(function_body guestFn_incorporate_child_on_success)en ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->active_child en parent ->has_word en(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log en parent P ->repayment_union_sites s P ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall a,P a ->memory z a=memory en a.
Proof.
intros M Visit Fr Gap Ev Evc Ch Hp Hi Band Pub Away Own Union Call.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(success_merge_cut en z parent child rv (proj1 Me) Evc Ch Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(repayment_keeps_owned_log en u parent P Fr Prefix Own)as Owned.
pose proof(owned_log_repayment s u last parent hp rv P M Fr Ev Hp Hi Band Pub (fun a I=>proj2(Away a I)) Union (reached_trans _ _ _ _ _ _ Visit At) Owned Cut)as Keep.
intros a A;rewrite Back,(Keep a A),(Prefix a(proj1(Away a A)));reflexivity.
Qed.

Theorem success_call_owned_log_frame {F}(s t:state 64 F) parent child hp (P:footprint):
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w) ->
owned_merge_log s parent P ->repayment_union_sites s P ->
evaluate(incorporate_success_call,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(success_call_entered incorporate_success_call s s t child None (proj1 M) Ch (reached_root _ _) Run (or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(success_body_owned_log_frame s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
End Qz1ae7.

Module Qz1ae8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz1ae7 Qz1adf Qz1adc Qz1ae6.
Definition owned_success_layouts {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=parent_log_cells bs tx msg ((old++fresh)++warm) parent in owned_merge_log s parent P /\repayment_union_sites s P.
Theorem owned_success_indexed_layout {F} (s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
startup_stack s parent previous ->
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(owned_merge_log s parent (parent_log_cells bs tx msg ((old++fresh)++warm) parent) /\repayment_union_sites s (parent_log_cells bs tx msg ((old++fresh)++warm) parent)) ->
evaluate(incorporate_success_call,s)=(None,t) ->
exists stop,w2n hp<=w2n stop /\indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
startup_stack t parent previous /\(forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i) /\
(placed_frame_buffer s parent ->placed_frame_buffer t parent).
Proof.
intros M Fr Gap Ch Stack L (Own & Union) E;pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(stop & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [Read| ->];[exact(Apart a Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(success_call_owned_log_frame s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit (parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl) Away Own Union E)as All.
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exists stop;split;[exact(proj1 Span)|split].
- apply(indexed_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|intros a I;apply Keep;now left].
- split;[|split;[exact Fields|]].
+ destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
split;[unfold active_child;rewrite(Keys (strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys (strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys (strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,top;rewrite (Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys (strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
+ unfold placed_frame_buffer;
intros(fp & Fkey & Lo & Size & High);exists fp;rewrite(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));split;[exact Fkey|].
change(scratchStart<=w2n(theWord(gas_cell t parent 24)) /\w2n(theWord(gas_cell t parent 32))<=w2n(theWord(gas_cell t parent 40)) /\w2n(theWord(gas_cell t parent 24))+w2n(theWord(gas_cell t parent 40))<=w2n fp).
rewrite (Fields 24 ltac:(cbn;auto)),(Fields 32 ltac:(cbn;auto)),(Fields 40 ltac:(cbn;auto 8));auto.
Qed.
End Qz1ae8.

Module Qz1ae9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz1ae7 Qz1adf Qz1adc Qz1ae6.
Import Qz1ae8 Qz1ada Qz170d Qze1d Qze55.
Definition parent_link_cells (ev:word 64):footprint:=fun a=>
exists i,List.In i [88;168;176] /\a=(ev+n2w i)%w.
Lemma parent_link_above ev a:frame_record ev ->parent_link_cells ev a ->w2n ev<=w2n a.
Proof.
intros(_ & Fit & _)(i & I & ->);change(w2n ev+280<=2965299200)in Fit.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Lemma parent_link_log {F}(s:state 64 F) ev P:
frame_record ev ->owned_merge_log s ev P ->owned_merge_log s ev (parent_link_cells ev).
Proof.
intros Fr(l & data & count & cap & L & V & Low & High & Pos & Fit & Room & _).
exists l,data,count,cap;split;[exact L|split;[exact V|split;[exact Low|split;[exact High|split;[exact Pos|split;[exact Fit|split;[exact Room|]]]]]]].
intros a Cell Hit;pose proof(parent_link_above ev a Fr Cell)as Bound.
destruct Hit as[(i & I & Eq)|Range];[rewrite Eq in Bound|lia].
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma success_link_slots {F}(s t:state 64 F) ev child hp P:
mapped s ->frame_record ev ->w2n child+280<=w2n ev ->active_child s ev ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->owned_merge_log s ev P ->
repayment_union_sites s (parent_link_cells ev) ->evaluate(incorporate_success_call,s)=(None,t) ->
forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Gap Ev Ch Ptr Limit Own Sites Run.
assert(Band:forall a,parent_link_cells ev a ->w2n a+8<=w2n hp \/w2n ev<=w2n a).
{ intros a H;right;exact(parent_link_above ev a Fr H). }
assert(Away:forall a,parent_link_cells ev a ->outside_refund ev a /\a<>(ev+n2w 96)%w).
{ intros a (i & I & ->);split;[intros j J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate Eq. }
intros i I;apply(success_call_owned_log_frame s t ev child hp _ M Fr Gap Ev Ch Ptr Limit Band
ltac:(exists 88;cbn;auto) Away (parent_link_log s ev P Fr Own) Sites Run).
exists i;split;[cbn;intuition congruence|reflexivity].
Qed.
Lemma owned_success_links {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first parent a b ->
owned_success_layouts s parent bs pl rows n bo arr tx log builder msg fence first ->
repayment_union_sites s (parent_link_cells parent) ->
evaluate(incorporate_success_call,s)=(None,t) ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first parent a b.
Proof.
intros M Fr Gap Ch (Stack & Ix) (_ & (floor & R) & Links) Sites Extra E.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout s t child parent previous bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Fr Gap Ch Stack L (Sites _ _ _ _ L) E)as(stop & _ & (_ & It) & _).
split;[exact(proj1(proj1 It))|].
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _).
pose proof(success_link_slots s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit Own Extra E)as Slots.
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Away:forall a,parent_log_cells bs tx msg ((old++fresh)++warm) parent a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros x [Read| ->];[exact(Apart x Read)|split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate]. }
pose proof(success_call_owned_log_frame s t parent child hp _ M Fr Gap (proj1 Stack) Ch Ptr Limit (parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr) (or_intror eq_refl) Away Own Union E)as All.
assert(Keep:forall x,lookup_layout_cell bs tx msg ((old++fresh)++warm) x ->memory t x=memory s x)by(intros x Read;apply All;left;now left).
destruct Layout as(_ & _ & _ & _ & _ & _ & Top & First & _ & _ & _ & _ & Warm & Group & _).
destruct(rollback_warm_members s hp floor parent msg old fresh warm a b _ Warm Group R Links)as(-> & _).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(P:forall r,List.In r [a;b] ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Member Row;apply(truncate_row_segments s t floor r Row Dom Byte);intros base len addr Seg Cell.
apply Keep;right;right;right;exists r,base,len;split;[apply in_or_app;right;exact Member|auto]. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)parent i=load_table(memory s)parent i)by(intros i J;unfold load_table;f_equal;exact(Slots i J)).
assert(H:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i J;unfold load_table;f_equal;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(Pa & Pb & Wa & Wb & Ra & Rb & Sep).
split;[exists floor;unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a ltac:(cbn;auto) Ra)(conj(P b ltac:(cbn;auto) Rb)Sep))))))|].
unfold child_message_links in *;rewrite !C,!H by auto;exact Links.
Qed.
End Qz1ae9.

Module Qz1aea.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzdb Qz10a8.
Open Scope N_scope.
Definition scratch_log_vector_from {F}(s:state 64 F)parent lower:=
exists l data count cap,gas_cell s parent 88=panSem.Word l /\vector_words s l data count cap /\
0<cap /\count<=cap /\lower<=w2n data /\w2n data+8*cap<=w2n l /\w2n l+24<=w2n parent.



Lemma scratch_vector_weaken {F}(s:state 64 F)parent lower smaller:
smaller<=lower ->scratch_log_vector_from s parent lower ->scratch_log_vector_from s parent smaller.
Proof.
intros Le(l & data & n & cap & Slot & Vec & Pos & Fit & Low & Span & End).
exists l,data,n,cap;exact(conj Slot(conj Vec(conj Pos(conj Fit(conj (N.le_trans _ _ _ Le Low)(conj Span End)))))).
Qed.
Lemma scratch_vector_same {F}(s t:state 64 F)parent lower:
memory t=memory s ->scratch_log_vector_from s parent lower ->scratch_log_vector_from t parent lower.
Proof.
intros Same(l & data & n & cap & Field & Vec & Rest);exists l,data,n,cap.
unfold vector_words,gas_cell in Field,Vec|-*;rewrite Same;exact(conj Field(conj Vec Rest)).
Qed.
Definition continuation_log_vector {F}(s:state 64 F)parent:=exists rec,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\
scratch_log_vector_from s parent (w2n rec+104).
End Qz1aea.

Module Qz1aeb.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Import Qz1ad6.
Import Qz1ae9 Qz1ae8 Qz1ae6 Qz11fc.
Import Qz1adf Qz1adc Qz1aea Qz1ad9 Qz11fa Qz1ae5 Qz1ab4 Qz95a Qz1ac6 Qz1ab6 Qz65e.



Definition deletion_set_preserves {F}(en:state 64 F) dst (P:footprint):=
forall u key val,reached (function_body guestFn_htab_union_into) en (function_body guestFn_htab_set) u ->has_word u(strlit "t")dst ->
has_word u(strlit "key")key ->has_word u(strlit "value")val ->
forall z rv,evaluate(function_body guestFn_htab_set,u)=(Some(panSem.Return rv),z) ->
forall a,P a ->memory z a=memory u a.

Lemma setters_from_preservation {F}(en:state 64 F) dst (P Q:footprint):
(forall a,P a ->Q a) ->deletion_set_preserves en dst Q ->framed_union_setters en dst P.
Proof.
intros Incl Keep u key val Visit T K V;right;intros z rv Run.
exists(fun a=>memory z a<>memory u a);split.
- intros a A Diff;exact(Diff(Keep u key val Visit T K V z rv Run a (Incl a A))).
- intros a H;destruct(classic(memory z a=memory u a));tauto.
Qed.
Definition parent_deletion_sites {F}(s:state 64 F) bs tx msg items parent:=
forall en dst src,reached incorporate_success_call s (function_body guestFn_htab_union_into) en ->
has_word en(strlit "dst")dst ->has_word en(strlit "src")src ->
gas_cell en src 24=panSem.Word(n2w 0) \/small_deletion_union en dst src parent \/
(deletion_set_preserves en dst (fun a=>lookup_layout_cell bs tx msg items a \/ w2n parent<=w2n a)) \/
(framed_union_setters en dst (parent_log_cells bs tx msg items parent) /\
exists keys nodes ord cap size stride,deletion_ready en dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap).
End Qz1aeb.

Module Qz1aec.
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
Definition deletion_arrays_clear {F}(s:state 64 F) tab stride a:=
forall keys nodes ord cap,gas_cell s tab 32=panSem.Word keys ->
gas_cell s tab 40=panSem.Word nodes ->gas_cell s tab 48=panSem.Word ord ->
gas_cell s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->
seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8).

Theorem deletion_step_low_cases {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=scratchStart ->deletion_arrays_clear s tab stride a ->
memory t a=memory s a \/gas_cell s tab 64=gas_cell s tab 80.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run Low Clear.
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ split;[left;change(scratchStart<=w2n tab)in Hi;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- left;assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- destruct(populated_set_cases_linked s t tab keys nodes ord pos next root b a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run)as[Keep|Full].
+ now left.
+ right;assert(N:w2n next=cap)by lia.
rewrite (proj2(Head 64 next ltac:(auto))),(proj2(Head 80 (n2w cap) ltac:(auto))).
now rewrite <-N,n2w_w2n.
Qed.

Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).

Lemma deletion_ready_at_setter {F}(en u:state 64 F) tab keys nodes ord cap size stride:
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
reached union_body en set_body u ->deletion_ready u tab keys nodes ord cap size stride.
Proof.
intros M Dst Ready Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(deletion_ready (state_frame u) tab keys nodes ord cap size stride);rewrite Eq.
refine(union_iteration_reached en (fun st=>deletion_ready st tab keys nodes ord cap size stride)
(proj1 M) _ union_write_site c Ready Site eq_refl).
intros entry finish rv At Set_ R.
destruct(union_setter_arguments en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(proj1(deletion_step entry finish tab keys nodes ord key cap size stride (Word val) rv R
(path_mapped _ _ _ _ M At) T K V Set_)).
Qed.

Import Qz39b.
Definition low_setter_obligations {F}(en:state 64 F) tab stride (P:footprint):=
forall u key val,reached union_body en set_body u ->
has_word u(strlit "t")tab ->has_word u(strlit "key")key ->has_word u(strlit "value")val ->
forall a,P a ->deletion_arrays_clear u tab stride a /\
(gas_cell u tab 64=gas_cell u tab 80 ->
forall z rv,evaluate(set_body,u)=(Some(panSem.Return rv),z) ->memory z a=memory u a).

Theorem deletion_setters_banded {F}(en:state 64 F) tab keys nodes ord cap size stride parent (P:footprint):
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord parent stride cap ->
(forall a,P a ->w2n a+8<=scratchStart) ->
low_setter_obligations en tab stride P ->
deletion_set_preserves en tab (fun a=>P a \/w2n parent<=w2n a).
Proof.
intros M Dst Ready Order Low Sites u key val At T K V z rv Run a [A|Above];
pose proof(path_mapped _ _ _ _ M At)as Mu;
pose proof(deletion_ready_at_setter en u tab keys nodes ord cap size stride M Dst Ready At)as R.
- destruct(Sites u key val At T K V a A)as(Clear & Crossing).
destruct(deletion_step_low_cases u z tab keys nodes ord key a cap size stride (Word val) rv R Mu T K V Run (Low a A) Clear)as[Keep|Full].
+ exact Keep.
+ exact(Crossing Full z rv Run).
- destruct Order as(Lo & ON & NK & KT & TP).
apply(deletion_step_keep u z tab keys nodes ord key a cap size stride (Word val) rv R Mu T K V Run).
+ change(scratchStart<=w2n a);lia.
+ unfold table_apart,seg_apart;lia.
Qed.
End Qz1aec.

Module Qz1aed.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz1ac2 Qz1ab8 Qz1ab7 Qz17d Qz182 Qz16e8 Qz1ab9 Qz16e7 Qz554 Qz179 Qz15a Qz50 Qz5a3 Qz59b Qz189 Qz176 Qz53b Qz154 Qz16f Qz15c Qz1ac0 Qz1ac1.
Import Qz519 Qz5ab Qz544 Qz181 Qz989 Qz183 Qz15e Qz644 Qz17c Qz159 Qz64 Qz46.

Import Qz645 Qz17f Qz1ab6 Qz15f Qza4 Qz4c Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1ac3 Qz1ac5.
Definition low_growth_spec {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
growth_entry_any s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma low_growth_stage {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->growth_header_offset off ->(forall s:state 64 F,growth_locals s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@low_growth_spec F cap stride q ->@low_growth_spec F cap stride(grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(grow_stage_frame key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & u & v & w & fin & Ew & _ & Space & Mu & _ & _ & _ & _ & _ & Keep & _ & Copy & _ & _ & End & Result & _).
rewrite <-Result,(Rest w fin tab next ret Rt Ew End a ltac:(lia) Apart),(Keep a (Apart off Ho)),(Copy a (or_introl High)),Mu;reflexivity.
Qed.
Lemma low_growth_finish {F} cap stride:@low_growth_spec F cap stride grow_finish.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(grow_finish_keep s t tab heap cap stride ret Entry E a);apply Apart;unfold growth_header_offset;lia.
Qed.
Theorem grow_keeps_old_words {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n heap ->(forall off,growth_header_offset off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert (Post:@low_growth_spec F cap stride grow_arrays).
{ unfold grow_arrays;apply (low_growth_stage _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (low_growth_stage _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (low_growth_stage _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold growth_header_offset;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply low_growth_finish. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart) end.
unfold growth_entry_any,growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.
Lemma grow_call_header_low {F}(s t:state 64 F) tab heap cap stride next:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
has_word t(strlit "t")tab /\node_header t tab(n2w 0)next(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body)) as Dom.
destruct(grow_header_above en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(grow_nodes_slot en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold has_word;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(grow_keeps_old_words en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\gas_cell mid tab off=panSem.Word w);rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _ (or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _ (or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.
Theorem new_node_grow_low {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_header t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->(forall off,(growth_header_offset off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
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
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).
destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_header_low two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(finish_unused_header u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(finish_node_footprint u finish tab next ret Tu(Hu 64 _ (or_intror(or_introl eq_refl))) End) as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply offset_equal in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.
End Qz1aed.

Module Qz1aee.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz1ac2 Qz1ab8 Qz1ab7 Qz17d Qz182 Qz16e8 Qz1ab9 Qz16e7 Qz554 Qz179 Qz15a Qz50 Qz5a3 Qz59b Qz189 Qz176 Qz53b Qz154 Qz16f Qz15c Qz1ac0 Qz1ac1.
Import Qz519 Qz5ab Qz544 Qz181 Qz989 Qz183 Qz15e Qz644 Qz17c Qz159 Qz64 Qz46.

Import Qz645 Qz17f Qz1ab6 Qz15f Qza4 Qz4c Qz7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1ac3 Qz1aed.
Theorem new_internal_grow_low {F}(s t:state 64 F) tab heap cap stride next bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,leaf_table_slot t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n heap_limit) /\
(forall cell,w2n cell+8<=w2n heap ->seg_apart cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
destruct(new_node_grow_low entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & Lo & Up) & Keep).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Nsp:leaf_table_slot pre tab 40 ns) by exact Ns.
destruct(initialize_internal_effect pre fin tab ns next bit ret Tp (bind_same _ _ _) Bp Nsp Tail) as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Out:forall cell,w2n heap_limit<=w2n cell ->~internal_cells ns next cell).
{ intros cell High;apply(internal_cells_apart cell ns next(2*cap) Bound Rn);right;lia. }
assert(Hi40:w2n heap_limit<=w2n(tab+n2w 40)%w)by(rewrite frame_slot_offset by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact(conj Lo Up)].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,initialized_word_elsewhere by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell Low Apart;change(memory fin cell=memory s cell).
rewrite Writes,initialized_word_elsewhere by (apply(internal_cells_apart cell ns next(2*cap) Bound Rn);left;lia).
change(memory z cell=memory s cell);apply Keep;[exact Low|].
intros off O;apply header_word_apart;[unfold growth_header_offset in O;lia|exact Rt|exact Apart].
Qed.
Theorem growing_split_low {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64) cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
node_header s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
w2n a+8<=w2n heap ->seg_apart a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run Low Apart.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(new_internal_grow_low entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Lo & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by exact(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
assert(Room:table_room tab ns ns ns 32(2*cap))by(unfold table_room;repeat split;lia).
assert(Ap:table_apart a tab ns ns ns 32(2*cap))by(unfold table_apart,seg_apart;repeat split;[exact Apart|left;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(relink_apart pre fin tab ns ns ns ni nl n p a 32(2*cap) ret Room Ap BI BL BN BP Tp Read (bind_same _ _ _));try exact Tail;try (apply bind_other;[discriminate|assumption]).
- exact(Keep a Low Apart).
Qed.
Theorem crossing_pair_low {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64) size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run Low.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:w2n next<=cap)by lia.
destruct(in_capacity_apart_leaf_layout entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(growing_split_low pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact Low;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try (rewrite Ni;lia);try lia;try apply bind_same;try (apply bind_other;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(new_leaf_apart entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma insert_path_crossing_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->
linked_nodes s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->w2n a+8<=w2n heap ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run Low.
destruct(insertion_setup_linked s t insertion_allocations nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Layu:apart_insertion_layout u tab keys nodes ord pos size stride cap)
by(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:node_header u tab(n2w 0)next cap stride)
by(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(crossing_pair_low u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li) Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail Low).
- unfold has_word;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold has_word;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.
Theorem comparison_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n a+8<=w2n heap ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord ka) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->has_word s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large Low O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(comparison_cases_linked s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia) Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(state_frame t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:state_frame pre=state_frame s)by reflexivity.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':apart_insertion_layout pre tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':node_header pre tab(n2w 0)next cap stride)by(change(node_header(state_frame pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':linked_nodes pre nodes(n2w size*n2w 8)%w live tag)by(change(linked_nodes(state_frame pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:heap_ptr_at pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(insert_path_crossing_low_linked pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) Mp Tp _ _ New Low).
+ unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
Theorem populated_set_low_linked {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64) live tag size stride cap value ret:
table_room tab keys nodes ord stride cap ->table_apart a tab keys nodes ord stride cap ->
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n a+8<=w2n heap ->
linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
leaf_table_slot s tab 56 root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large Low O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_linked_result entry z tab (n2w size) nodes root live tag val eq_refl Len Ns Rs O Live Call) as (leaf & -> & Valid & _).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(Lf:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in End;cbn [evaluate_body zero_leaf_guard eval] in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
assert(Same:memory st0 a=memory s a)by(change(memory(state_frame st0)a=memory(state_frame s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:heap_ptr_at st0 heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 existing_key_address=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(state_frame st0));rewrite F0;exact M).
refine(comparison_low_linked st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(apart_insertion_layout(state_frame st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large Low ltac:(change(linked_nodes(state_frame st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O) Live B
ltac:(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(leaf_table_slot(state_frame st0)tab 56 root);rewrite F0;exact Rs) Mst _ _ Adr _ Width Lf(B leaf Valid) _ End).
- unfold st0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qz1aee.

Module Qz1aef.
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
Import Qz1aec Qz1aee.
Theorem deletion_step_low {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_through (w2n a+8)(globals s) ->deletion_arrays_clear s tab stride a ->
memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run (hp & Hpg & Low & Up) Clear.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:table_room tab keys nodes ord stride cap)by(unfold table_room;lia).
assert(Ap:table_apart a tab keys nodes ord stride cap).
{ split;[left;lia|].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:root_known_empty s tab)by exact(proj2 Rs).
pose proof(empty_setter_apart s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia) ltac:(lia) Lay Run) as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold seg_apart in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(internal_cells_apart a nodes next cap ltac:(lia) R3 Sn Int).
+ exact(order_slot_apart a ord pos cap ltac:(lia) R4 So Ord).
+ cbn in In;subst a;apply(header_word_apart _ tab i ltac:(lia) R1 St);reflexivity.
- apply(populated_set_low_linked s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Bsz Width Hpg Up Hi Fit Large Low O Rr
ltac:(intros i L;cbv beta in L;lia) ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia) Rs M T K V Run).
Qed.


Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).
Lemma union_setter_floor {F}(en u:state 64 F) tab low:
mapped en ->has_word en(strlit "dst")tab ->allocated_through low(globals en) ->
reached union_body en set_body u ->allocated_through low(globals u).
Proof.
intros M Dst Floor Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(allocated_through low(globals(state_frame u)));rewrite Eq.
refine(union_iteration_reached en (fun st=>allocated_through low(globals st))
(proj1 M) _ union_write_site c Floor Site eq_refl).
intros entry finish rv At Set_ R.
exact(table_run_floor entry finish set_body _ low ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M At) R Set_ (or_intror(ex_intro _ rv eq_refl))).
Qed.

Import Qz39b.
Lemma low_setter_from_arrays {F}(en:state 64 F) tab keys nodes ord cap size stride (P:footprint):
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
(forall a,P a ->allocated_through (w2n a+8)(globals en)) ->
(forall u,reached union_body en set_body u ->forall a,P a ->deletion_arrays_clear u tab stride a) ->
low_setter_obligations en tab stride P.
Proof.
intros M Dst Ready Floor Arrays u key val Hit T K V a A.
pose proof(Arrays u Hit a A)as Clear;split;[exact Clear|intros _ z rv Run].
exact(deletion_step_low u z tab keys nodes ord key a cap size stride (Word val) rv
(deletion_ready_at_setter en u tab keys nodes ord cap size stride M Dst Ready Hit)
(path_mapped _ _ _ _ M Hit) T K V Run (union_setter_floor en u tab _ M Dst (Floor a A) Hit) Clear).
Qed.
End Qz1aef.

Module Qz1af0.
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
Lemma linked_arrays_clear {F}(s:state 64 F) tab keys nodes ord pos next root size stride cap live tag a:
linked_post s tab keys nodes ord pos next root size stride cap live tag ->
cap<dimword 64 ->
seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8) ->
deletion_arrays_clear s tab stride a.
Proof.
intros(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _) Small Apart k n o c K N O C Limit.
rewrite (proj2 Ks) in K;rewrite (proj2 Ns) in N;rewrite (proj2 Os) in O.
rewrite (proj2(Head 80 (n2w cap) ltac:(auto))) in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia).
now subst c.
Qed.
Theorem deletion_step_arrays {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64) ocap size stride value ret:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_through (w2n a+8)(globals s) ->deletion_arrays_clear s tab stride a ->
deletion_arrays_clear t tab stride a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M T K V Run (base & Base & Low & _) Clear.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Apart:seg_apart a keys ((cap+1)*stride) /\seg_apart a nodes ((cap+1)*32) /\seg_apart a ord ((cap+1)*8)).
{ destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
exact(Clear keys nodes ord cap (proj2 Ks)(proj2 Ns)(proj2 Os)(proj2(Head 80 _ (or_intror(or_intror(or_introl eq_refl))))) Cb). }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
exact(linked_arrays_clear t tab keys nodes ord pos' next' root' size stride cap _ _ a Post' Small Apart).
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ exact(linked_arrays_clear t tab keys nodes ord pos next root size stride cap _ _ a Same Small Apart).
+ destruct Arr as(_ & _ & _ & B1 & B2 & _).
rewrite Hpg in Base;injection Base as <-.
apply(linked_arrays_clear t tab hp ns os _ _ root' size stride (2*cap) _ _ a Post' Small2).
unfold seg_apart;repeat split;left;lia.
Qed.

Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation set_body := (function_body guestFn_htab_set).
Theorem union_setter_arrays {F}(en u:state 64 F) tab keys nodes ord cap size stride a:
mapped en ->has_word en(strlit "dst")tab ->
deletion_ready en tab keys nodes ord cap size stride ->
allocated_through (w2n a+8)(globals en) ->deletion_arrays_clear en tab stride a ->
reached union_body en set_body u ->deletion_arrays_clear u tab stride a.
Proof.
intros M Dst Ready Floor Init Hit.
destruct(union_setter_arguments en u tab(proj1 M) Dst Hit)as(c & k & v & Site & _ & _ & _ & _ & Eq).
change(deletion_arrays_clear (state_frame u) tab stride a);rewrite Eq.
refine(union_iteration_reached en (fun st=>deletion_arrays_clear st tab stride a)
(proj1 M) _ union_write_site c Init Site eq_refl).
intros entry finish rv At Set_ R.
destruct(union_setter_arguments en entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _).
exact(deletion_step_arrays entry finish tab keys nodes ord key a cap size stride (Word val) rv
(deletion_ready_at_setter en entry tab keys nodes ord cap size stride M Dst Ready At)
(path_mapped _ _ _ _ M At) T K V Set_ (union_setter_floor en entry tab _ M Dst Floor At) R).
Qed.

Lemma initial_deletion_arrays {F}(en:state 64 F) tab keys nodes ord cap size stride parent a:
deletion_ready en tab keys nodes ord cap size stride ->
scratch_table_order tab keys nodes ord parent stride cap ->
w2n a+8<=scratchStart ->
(forall ns,gas_cell en tab 40=panSem.Word ns ->w2n ns<scratchStart ->
deletion_arrays_clear en tab stride a) ->
deletion_arrays_clear en tab stride a.
Proof.
intros(k & n & o & pos & next & root & tag & c & Post & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place)
(Lo & ON & NK & KT & TP) Low Heap.
destruct Place as[(-> & -> & -> & -> & _)|(_ & _ & NO & (hp & _ & End & Hi))].
- apply(linked_arrays_clear en tab keys nodes ord pos next root size stride cap _ _ a Post
ltac:(change(dimword 64)with 18446744073709551616;lia)).
unfold seg_apart;repeat split;left;lia.
- destruct Post as(_ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
apply(Heap n (proj2 Ns));change(w2n hp<=scratchStart)in Hi;lia.
Qed.
End Qz1af0.

Module Qz1af1.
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

Lemma scratch_scope_aligned {F} name expr tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> word_arg expr=true ->
evaluate(DecCall name One (strlit "scratch_alloc") [expr] tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=guest_table /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\ aligned 3 ptr=true /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn [extra.OPT_MMAP] in A;destruct (eval s expr) as [v|] eqn:V in A;try discriminate A;injection A as <-.
destruct (word_arg_value _ _ _ Arg V) as [bytes ->];unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return bytes _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) scratch_key=Some(ValWord p)) in S0;rewrite Sp in S0;injection S0 as <-.
change (FLOOKUP (globals s) frame_key=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(scratch_base bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact (eq_trans Cz C)|apply Room,Order|].
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
has_word s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->gas_cell u tab i=if N.eq_dec i off then panSem.Word val else gas_cell s tab i.
Proof.
intros T V E i Small Off;destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ T) V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply offset_equal in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold has_word in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(return_after_store _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local) ltac:(resolve_local) put)as effect end;
destruct(store_keeps_bindings _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put) previous_code)as new_code.

Theorem deletion_table_fields_cursor {F}(s t:state 64 F)tab fp parent ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n tab ->w2n tab+88<=w2n parent ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord tab) ->
has_word s(strlit "t")tab ->has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "stride")(n2w 24) ->
has_word s(strlit "cap")(n2w 4) ->has_word s(strlit "ncap")(n2w 4) ->
evaluate(Qz2ae.table_fields,s)=(Some(panSem.Return ret),t) ->
exists keys nodes ord,ret=ValWord tab /\scratch_table_order tab keys nodes ord parent 24 4 /\aligned 3 nodes=true /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros Code Floor Order Roof Fp Sp T KL Str Cap Ncap Run;cbv[Qz2ae.table_fields table_header function_body guestFn_htab_new_scratch body]in Run.
record_field tab 0 (n2w 20:word 64) Run Code s0 R0 C0 Field0.
record_field tab 8 (n2w 24:word 64) R0 C0 s1 R1 C1 Field1.
record_field tab 16 (n2w 4:word 64) R1 C1 s2 R2 C2 Field2.
record_field tab 24 (n2w 0:word 64) R2 C2 s3 R3 C3 Field3.
lazymatch type of R3 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s3 t fp tab ret C3 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R3)as(s4 & last4 & keys & bytes4 & Value4 & Loc4 & Mem4 & C4 & Gl4 & Low4 & Span4 & Al4 & Back4 & Gb4 & R4);
assert(E4:eval s3 e=Some(ValWord(n2w 120)))by resolve_local end.
rewrite E4 in Value4;injection Value4 as <-;change(w2n keys+120<=w2n tab)in Span4.
assert(Field4:forall i,gas_cell s4 tab i=gas_cell s3 tab i)by(unfold gas_cell;now rewrite Mem4).
record_field tab 32 (keys) R4 C4 s5 R5 C5 Field5.
lazymatch type of R5 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s5 last4 fp keys ret C5 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R5)as(s6 & last6 & nodes & bytes6 & Value6 & Loc6 & Mem6 & C6 & Gl6 & Low6 & Span6 & Al6 & Back6 & Gb6 & R6);
assert(E6:eval s5 e=Some(ValWord(n2w 160)))by resolve_local end.
rewrite E6 in Value6;injection Value6 as <-;change(w2n nodes+160<=w2n keys)in Span6.
assert(Field6:forall i,gas_cell s6 tab i=gas_cell s5 tab i)by(unfold gas_cell;now rewrite Mem6).
record_field tab 40 (nodes) R6 C6 s7 R7 C7 Field7.
lazymatch type of R7 with evaluate(DecCall ?key One _ [?e] ?tail,_)=_=>destruct(scratch_scope_aligned key e tail s7 last6 fp nodes ret C7 ltac:(resolve_global) ltac:(resolve_global) ltac:(lia) eq_refl R7)as(s8 & last8 & ord & bytes8 & Value8 & Loc8 & Mem8 & C8 & Gl8 & Low8 & Span8 & Al8 & Back8 & Gb8 & R8);
assert(E8:eval s7 e=Some(ValWord(n2w 40)))by resolve_local end.
rewrite E8 in Value8;injection Value8 as <-;change(w2n ord+40<=w2n nodes)in Span8.
assert(Field8:forall i,gas_cell s8 tab i=gas_cell s7 tab i)by(unfold gas_cell;now rewrite Mem8).
record_field tab 48 (ord) R8 C8 s9 R9 C9 Field9.
record_field tab 56 (n2w 0:word 64) R9 C9 s10 R10 C10 Field10.
record_field tab 64 (n2w 1:word 64) R10 C10 s11 R11 C11 Field11.
record_field tab 72 (n2w 0:word 64) R11 C11 s12 R12 C12 Field12.
record_field tab 80 (n2w 4:word 64) R12 C12 s13 R13 C13 Field13.
assert(LastT:has_word s13(strlit "t")tab)by resolve_local.
rewrite evaluate_eqn in R13;cbn[evaluate_body eval]in R13;rewrite LastT in R13;destruct(_<=?_)in R13;[injection R13 as <- <-|discriminate R13].
exists keys,nodes,ord;split;[reflexivity|split;[unfold scratch_table_order;change((4+1)*8)with 40;change((4+1)*32)with 160;change((4+1)*24)with 120;lia|split;[exact Al6|]]].
split;[|split;[rewrite Gb4,Gb6,Gb8;change(FLOOKUP(globals s13)scratch_key=Some(ValWord ord));resolve_global|lia]].
intros i w In;unfold gas_cell;rewrite Back4,Back6,Back8;change(gas_cell s13 tab i=panSem.Word w).
assert(Small:i<88).
{ clear - In;unfold deletion_header_words in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity. }
rewrite (Field13 i Small eq_refl),(Field12 i Small eq_refl),(Field11 i Small eq_refl),
(Field10 i Small eq_refl),(Field9 i Small eq_refl),(Field8 i),(Field7 i Small eq_refl),
(Field6 i),(Field5 i Small eq_refl),(Field4 i),(Field3 i Small eq_refl),
(Field2 i Small eq_refl),(Field1 i Small eq_refl),(Field0 i Small eq_refl).
clear - In;unfold deletion_header_words in In;repeat destruct In as[In|In];
[..|contradiction];injection In as <- <-;reflexivity.
Qed.
Theorem scratch_deletion_constructor_full {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
FLOOKUP(globals t)scratch_key=Some(ValWord ord) /\w2n fp<=w2n ord.
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(scratch_scope_aligned (strlit "t")(panLang.Const(n2w 88)) table_header s t fp sp ret C Fp Sp Order eq_refl Run)
as(entry & last & tab & bytes & Val & L & _ & Ce & G & Low & Ext & At & Mt & Gt & Tail).
injection Val as <-;change(w2n tab+88<=w2n sp)in Ext.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(stride & u & Str & T & ->).
assert(Str24:stride=ValWord(n2w 24)).
{ cbn[eval extra.OPT_MMAP]in Str;rewrite L,FLOOKUP_UPDATE,Key in Str;injection Str as <-;vm_compute;reflexivity. }
subst stride;destruct(returned_decl _ _ _ _ _ _ _ T)as(cap & z & Value & Guard & ->).
cbn[eval set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Value;injection Value as <-.
lazymatch type of Guard with evaluate(_,?en)=_=>set(st:=en)in Guard end.
assert(Ncap:has_word st(strlit "ncap")(n2w 4))by reflexivity.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard.
change(negb(bool_decide ((n2w 0:word 64)=n2w 0)))with false in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;cbn[evaluate_body]in Guard.
assert(Tb:has_word st(strlit "t")tab /\has_word st(strlit "key_len")(n2w 20) /\has_word st(strlit "stride")(n2w 24) /\has_word st(strlit "cap")(n2w 4)).
{ unfold st,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,!FLOOKUP_UPDATE;auto. }
destruct Tb as(Tb & K & S & P).
destruct(deletion_table_fields_cursor st z tab fp sp ret Ce Floor Low Ext ltac:(change(FLOOKUP(globals entry)frame_key=Some(ValWord fp));rewrite G,FLOOKUP_UPDATE;exact Fp) ltac:(change(FLOOKUP(globals entry)scratch_key=Some(ValWord tab));rewrite G,FLOOKUP_UPDATE;reflexivity) Tb K S P Ncap Guard)as(keys & nodes & ord & -> & Layout & An & Fields & Cur & Fo).
exists tab,keys,nodes,ord;split;[reflexivity|split;[exact At|split;[exact An|split;[exact Layout|split;[intros i w In;unfold gas_cell;rewrite Mt;exact(Fields i w In)|split;[rewrite Gt;exact Cur|exact Fo]]]]]].
Qed.

Theorem scratch_deletion_constructor_aligned {F}(s t:state 64 F)fp sp ret:
code s=guest_table ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 4) ->
evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab keys nodes ord,ret=ValWord tab /\aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord sp 24 4 /\
(forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w).
Proof.
intros C Floor Order Fp Sp Key Cap Run.
destruct(scratch_deletion_constructor_full s t fp sp ret C Floor Order Fp Sp Key Cap Run)
as(tab & keys & nodes & ord & Ret & At & An & Layout & Fields & _).
exists tab,keys,nodes,ord;exact(conj Ret(conj At(conj An(conj Layout Fields)))).
Qed.
End Qz1af1.

Module Qz1af2.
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
Theorem scratch_table_initial_count {F} (s t:state 64 F) fp sp keylen cap ret :
code s=guest_table -> has_word s (strlit "key_len") keylen -> has_word s (strlit "cap") cap ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists tab,ret=ValWord tab /\gas_cell t tab 24=panSem.Word(n2w 0).
Proof.
intros C Key Cap Fp Sp Ord E.
destruct(scratch_scope (strlit "t")(panLang.Const(n2w 88)) table_header s t fp sp ret C Fp Sp Ord eq_refl E)
as(entry & last & base & bytes & Vbytes & L & M & Cu & Gu & Low & Ext & Mt & Gt & Tail).
injection Vbytes as <-.
assert(A:scratch_state entry (globals s) fp base) by exact(conj Gu(conj Fp Low)).
assert(Room:w2n base+88<=dimword 64)by(change(w2n base+88<=w2n sp)in Ext;pose proof(w2n_lt sp);lia).
unfold gas_cell;rewrite Mt.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
destruct (op_returns_word _ _ _ _ V) as (stride & ->).
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") cap) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord] in Guard.
assert (Fields:exists (st:state 64 F),code st=code entry /\ globals st=globals entry /\ memory st=memory entry /\
has_word st (strlit "t") base /\ scalar_bindings table_names st /\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context [if negb ?b then _ else _]=>destruct (negb b) in Guard end.
- rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap].
- rewrite (evaluate_eqn panLang.Skip) in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap]. }
destruct Fields as (st & Cst & Gst & Mst & Base & Scalars & Done).
assert (Ast:scratch_state st (globals s) fp base) by (unfold scratch_state;rewrite Gst;exact A).
pose proof(scratch_fields_sound _ _ _ _ table_fields_checked st z _ _ _ _ _ (eq_trans Cst Cu) Ast Base Scalars Room Done)as(Ret & _).
exists base;split;[exact Ret|].
assert(Cursors:scratch_cursors st fp base).
{ unfold scratch_cursors;rewrite Gst,Gu,!FLOOKUP_UPDATE;auto. }
exact(scratch_fields_zero_count st z base fp base ret (eq_trans Cst Cu) Cursors Base Scalars ltac:(discriminate) Done).
Qed.
End Qz1af2.

Module Qz1af3.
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
Definition published_deletion_aligned {F}(t:state 64 F)(child:word 64):=exists tab fp,scratch_below t fp tab /\w2n tab+88<=w2n child /\
(scratchStart<=w2n fp ->exists keys nodes ord,aligned 3 tab=true /\aligned 3 nodes=true /\scratch_table_order tab keys nodes ord child 24 4 /\
forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->gas_cell t tab i=panSem.Word w) /\
(empty_word t ->gas_cell t child 136=panSem.Word tab).

Lemma bound_deletion_aligned {F}:constructor_post (@published_deletion_aligned F) table_binding.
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
- intro Floor;destruct(scratch_deletion_constructor_aligned entry z fp sp (ValWord tab) (proj1 M) Floor (proj1 Ord) Fp Sp eq_refl eq_refl Call)as(tab' & keys & nodes & ord & [= <-] & At & An & Layout & Fields).
exists keys,nodes,ord;split;[exact At|split;[exact An|]];split.
+ unfold scratch_table_order in *;intuition lia.
+ intros i w In;pose proof In as Bound;assert(i<=80)by(unfold deletion_header_words in Bound;repeat destruct Bound as[Bound|Bound];try contradiction;injection Bound as <- <-;lia).
change(memory last (tab+n2w i)%w=panSem.Word w).
destruct(saved_deletion_count u last fp tab child (tab+n2w i)%w ret Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)as(_ & Keep).
rewrite Keep,Other;[exact(Fields i w In)|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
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
Theorem frame_new_deletion_aligned {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order(w2n child)(globals t) /\handler_frame_cells child /\published_deletion_aligned t child.
Proof.
apply(frame_new_observation published_deletion_aligned).
apply(constructor_prefix_post _ 4 after_bitmap eq_refl eq_refl).
exact bound_deletion_aligned.
Qed.



(* The real frame initialization establishes the companion deletion-table invariant for the new frame's table. *)
End Qz1af3.

Module Qz1af4.
Import Parameters.
Import Qze5.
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
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4c Qz150 Qzda Qz4ab Qz968 Qz39b Qz965 Qz2b2 Qz2f0 Qz952.
Import Qz1ab4 Qz1abc Qz1abb Qz1abd Qz2af Qz2a6 Qz5f.
Definition empty_deletion_header (tab keys nodes ord:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(deletion_header_words keys nodes ord) /\a=(tab+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(deletion_header_words keys nodes ord) ->m(tab+n2w i)%w=panSem.Word w|}.
intros m n Same Read i w At;rewrite Same;[exact(Read i w At)|exists i,w;auto].
Defined.
End Qz1af4.

Module Qz1af5.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* At frame creation the deletion table header lies below the log data buffer: frame_new allocates the
   log list (header l, data) before the deletion table (header tab) in the downward scratch arena. *)
Definition published_log_table {F}(t:state 64 F)(e:word 64):=exists l data tab,
gas_cell t e 88=panSem.Word l /\gas_cell t l 0=panSem.Word data /\w2n tab+88<=w2n data /\w2n data<=w2n l /\
(empty_word t ->gas_cell t e 136=panSem.Word tab).

Theorem after_bitmap_log_table {F}(s t:state 64 F) fp e msg rv:
mapped s ->scratch_below s fp e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->published_log_table t e.
Proof.
intros M (sp & Fp & Sp & Ord & Ceiling) Ev Mg Room Run.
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
assert(Fr:forall a,w2n data<=w2n a<w2n e+96 ->memory last a=memory u a).
{ intros a Range;exact(proj2(log_header_survives_suffix u last fp data e a rv Mu Au Eu Room Range Tail)). }
assert(Fields:forall i,i<=16 ->gas_cell last l i=gas_cell z l i).
{ intros i I;unfold gas_cell;rewrite Fr.
- apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite frame_slot_offset by lia;lia. }
(* the two field stores before the table binding keep the scratch pointer at data *)
destruct(return_after_store _ _ _ _ _ _ Tail)as(u1 & Put1 & Tail1).
destruct(store_keeps_bindings _ _ _ _ Put1)as(L1 & G1).
destruct(return_after_store _ _ _ _ _ _ Tail1)as(u2 & Put2 & Tail2).
destruct(store_keeps_bindings _ _ _ _ Put2)as(L2 & G2).
assert(M2:mapped u2)by exact(mapped_preserved _ _ _ _ Put2(mapped_preserved _ _ _ _ Put1 Mu)).
assert(Fp2:FLOOKUP(globals u2)frame_key=Some(ValWord fp))by(rewrite G2,G1,Gl;exact Fz).
assert(Sp2:FLOOKUP(globals u2)scratch_key=Some(ValWord data))by(rewrite G2,G1,Gl;exact Sz).
assert(E2:has_word u2(strlit "e")e)by(unfold has_word;rewrite L2,L1;exact Eu).
assert(Mg2:has_word u2(strlit "msg")msg)by(unfold has_word;rewrite L2,L1,Loc;exact Mge).
change(evaluate(table_binding,u2)=(Some(panSem.Return rv),last))in Tail2.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail2)as(args2 & b2 & ls2 & sh2 & rv2 & z2 & last2 & [= <-] & Look2 & Call2 & Body2 & Elast).
assert(Fn2:FLOOKUP guest_table(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite(proj1 M2),Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?en)=_=>set(entry2:=en) in Call2 end.
destruct(scratch_table_region entry2 z2 fp data(n2w 20)(n2w 4)rv2(proj1 M2)eq_refl eq_refl Fp2 Sp2 Floor Call2)
as(tab & low & -> & Lo & Hi & Ext & G & _).
destruct(return_after_store _ _ _ _ _ _ Body2)as(u3 & Put3 & Tail3).
lazymatch type of Put3 with evaluate(_,?st)=_=>set(pre:=st) in Put3 end.
assert(Ew:has_word pre(strlit "e")e /\has_word pre(strlit "del")tab /\has_word pre(strlit "msg")msg)
by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ew as(Ew & Dw & Mw).
destruct(stored_word pre u3 _ (Var Local(strlit "del")) _ _ (increment_eval pre _ e (n2w 136) Ew) Dw Put3)as(_ & Pub3 & _).
destruct(store_keeps_bindings _ _ _ _ Put3)as(L3 & G3).
assert(E3:has_word u3(strlit "e")e)by(unfold has_word;rewrite L3;exact Ew).
assert(M3:mapped u3)by exact(mapped_preserved _ _ _ _ Put3(mapped_preserved _ _ _ _ Call2 M2)).
assert(A3:scratch_below u3 fp e).
{ exists low;rewrite G3;change(globals pre)with(globals z2);rewrite G,!FLOOKUP_UPDATE;split;[exact Fp2|split;[reflexivity|lia]]. }
change(published_log_table last e).
exists l,data,tab;split;[|split;[|split;[lia|split;[lia|]]]].
- unfold gas_cell;rewrite Fr;[exact Pub|rewrite frame_slot_offset by lia;lia].
- rewrite Fields by lia;exact D.
- intros(w & End).
assert(Gempty:FLOOKUP(globals last2)(strlit "evm_empty")=FLOOKUP(globals u3)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 1) after_table_store _ u3 last2 _ (proj1 M3) Tail3);vm_compute;reflexivity. }
subst last.
change(FLOOKUP(globals last2)(strlit "evm_empty")=Some(ValWord w))in End;rewrite Gempty in End.
change(memory last2 (e+n2w 136)%w=panSem.Word tab).
rewrite(saved_deletion_handle u3 last2 fp e (e+n2w 136)%w rv M3 A3 (ex_intro _ w End) E3).
+ exact Pub3.
+ intros k [<-|[]];exists msg;unfold has_word;rewrite L3;exact Mw.
+ split;[rewrite frame_slot_offset by lia;lia|reflexivity].
+ exact Tail3.
Qed.

Lemma log_table_post {F}:constructor_post(fun(t:state 64 F)e=>published_log_table t e)after_bitmap.
Proof.
intros s t child msg ret M (fp & sp & Fp & Sp & Ord) E Msg Room Run.
exact(after_bitmap_log_table s t fp child msg ret M(ex_intro _ sp(conj Fp(conj Sp Ord)))E Msg Room Run).
Qed.

(* The seed at frame creation: the new frame's deletion header lies below its log data buffer. *)
Theorem frame_new_log_table {F}(s t:state 64 F) msg ret:
mapped s ->has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\handler_frame_cells child /\published_log_table t child.
Proof.
intros M Msg Run.
destruct(frame_new_observation(fun(x:state 64 F)e=>published_log_table x e)s t msg ret log_table_post M Msg Run)as(child & -> & _ & Cells & P).
exists child;split;[reflexivity|split;[exact Cells|exact P]].
Qed.

(* Refund obligation (1) from the parent's placement at the same state: the parent's current log
   header/data and deletion handle with the creation-time order tab+88 <= data. *)
Definition parent_log_table {F}(s:state 64 F)(parent:word 64):=exists l data tab,
gas_cell s parent 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\gas_cell s parent 136=panSem.Word tab /\w2n tab+88<=w2n data.
End Qz1af5.

Module Qz1af6.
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

Import Qz1ac6.
Definition bounded_deletion_cell {F}(s:state 64 F)(tab a:word 64):=
(w2n tab<=w2n a /\w2n a<w2n tab+88) \/
exists nodes cap,cap<134217728 /\gas_cell s tab 40=panSem.Word nodes /\gas_cell s tab 80=panSem.Word(n2w cap) /\w2n nodes<=w2n a /\w2n a<w2n nodes+(cap+1)*32.

(* Any writer that keeps the live cells and memaddrs, and does not lower the heap floor, keeps the invariant. *)
Theorem bounded_deletion_frame {F}(s t:state 64 F)(tab okeys onodes oord:word 64) ocap size stride:
deletion_ready s tab okeys onodes oord ocap size stride ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,bounded_deletion_cell s tab a ->memory t a=memory s a) ->
deletion_ready t tab okeys onodes oord ocap size stride.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) Dom Mono Keep.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & (D40 & V40) & _).
pose proof Dist as(Rt & Rn & _).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
assert(Hd:forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Oo;apply Keep;left;rewrite frame_slot_offset by lia;lia. }
assert(Nd:forall j k,w2n j<=cap ->k<32 ->memory t(node_field_word nodes j(n2w k))=memory s(node_field_word nodes j(n2w k))).
{ intros j k Bj Kb;apply Keep;right;exists nodes,cap;split;[exact Cb|];split;[exact V40|split;[exact V80|]].
rewrite(bounded_node_field nodes j(n2w k)cap Rn Bj);[|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]].
rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia);lia. }
assert(Bd:forall i:word 64,0<w2n i<w2n next ->w2n i<=cap)by(intros i L;lia).
exists keys,nodes,ord,pos,next,root,tag,cap.
split;[split;[|split;[|split]]|].
- apply(linked_keep s t);[exact Dom| |exact O].
intros j k Lj K;apply Nd;[exact(Bd j Lj)|lia].
- apply(header_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Head].
- apply(layout_transfer s t);[exact Dom|intros off In;apply Hd;cbn in In;lia|exact Lay].
- split;[rewrite Dom;exact(proj1 Rs)|unfold gas_cell;rewrite Hd by lia;exact(proj2 Rs)].
- split;[exact KN|split;[intros i k Bi In;rewrite Dom;exact(Mapped i k Bi In)|]].
repeat(split;[eassumption|]).
split;[exact(Mono _ Floor)|].
destruct Place as[Orig|(Sk & KE & NO & Fo)];[left;exact Orig|right;exact(conj Sk(conj KE(conj NO(Mono _ Fo))))].
Qed.
End Qz1af6.

Module Qz1af7.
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
Import Qz4c Qz150 Qzda Qz4ab Qz968 Qz39b Qz965 Qz2b2 Qz2f0 Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f Qz40a Qz16e9.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1ab4 Qz1aea Qz843.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* A suspended frame's refund packet: its log header and data, its deletion table handle with the
   creation-time order tab+88 <= data while the data stays in scratch (a grow moves it to the heap), and the deletion table itself (ready, with the scratch order of
   its original arrays below the frame). *)
Definition parent_packet {F}(s:state 64 F)(p:word 64):=exists l data tab keys nodes ord cap size stride,
gas_cell s p 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\gas_cell s p 136=panSem.Word tab /\
(scratchStart<=w2n data ->w2n tab+88<=w2n data) /\
deletion_ready s tab keys nodes ord cap size stride /\scratch_table_order tab keys nodes ord p stride cap.

(* The cells the packet reads. *)
Definition packet_cell {F}(s:state 64 F)(p a:word 64):=
a=(p+n2w 88)%w \/a=(p+n2w 136)%w \/(exists l,gas_cell s p 88=panSem.Word l /\a=(l+n2w 0)%w) \/
(exists tab,gas_cell s p 136=panSem.Word tab /\bounded_deletion_cell s tab a).

Theorem packet_frame {F}(s t:state 64 F) p:
parent_packet s p ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,packet_cell s p a ->memory t a=memory s a) ->parent_packet t p.
Proof.
intros(l & data & tab & keys & nodes & ord & cap & size & stride & P88 & L0 & P136 & Ord & Ready & Order) Dom Mono Keep.
exists l,data,tab,keys,nodes,ord,cap,size,stride.
split;[unfold gas_cell;rewrite Keep by(left;reflexivity);exact P88|].
split;[unfold gas_cell;rewrite Keep by(right;right;left;exists l;split;[exact P88|reflexivity]);exact L0|].
split;[unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact P136|].
split;[exact Ord|split;[|exact Order]].
apply(bounded_deletion_frame s t tab keys nodes ord cap size stride Ready Dom Mono).
intros a A;apply Keep;right;right;right;exists tab;exact(conj P136 A).
Qed.

(* frame_open publishes the new frame's log header, data and deletion handle with tab+88 <= data. *)
Theorem frame_open_log_table {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->empty_word t ->
exists child,ret=ValWord child /\handler_frame_cells child /\parent_log_table t child.
Proof.
intros Map Ev Cont K Msg E Empty.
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
destruct (frame_new_deletion_aligned entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & tab & fp & (sp & Fp & Sp & Ord) & Head & Fresh & Pub).
destruct (frame_new_log_table entry u msg (ValWord child) Map eq_refl New) as (c & Eq & _ & (l & data & tab' & P88 & L0 & Ord' & Dl & P136)).
injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n tab) /\ (forall a,w2n tab<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z tab child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp (conj Fp(conj Sp Ord)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(_ & Keep).
destruct Empty as(w & End).
assert(G:FLOOKUP(globals z)(strlit "evm_empty")=FLOOKUP(globals v)(strlit "evm_empty")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
change(FLOOKUP(globals z)(strlit "evm_empty")=Some(ValWord w))in End;rewrite G in End.
assert(Eu:empty_word u)by(exists w;exact End).
pose proof(Pub Eu)as T1;pose proof(P136 Eu)as T2;rewrite T1 in T2;injection T2 as <-.
pose proof(proj1 Cells)as Room.
assert(Lo:w2n tab<=w2n child)by lia.
exists child;split;[exact Result|split;[exact Cells|]].
exists l,data,tab;split;[|split;[|split;[|lia]]].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact P88|rewrite frame_slot_offset by lia;lia].
- change(memory z(l+n2w 0)%w=panSem.Word data);rewrite Keep;[exact L0|rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia].
- change(memory z(child+n2w 136)%w=panSem.Word tab);rewrite Keep;[exact T1|rewrite frame_slot_offset by lia;lia].
Qed.

Local Transparent guest_table.
(* Seed: at the reached frame_open of the actual program, the new frame's refund packet holds. *)



(* Consumer side: a packet at the dispatch state gives refund obligation (1) and the readiness part of (3)
   at any state with the same memory, memaddrs, and a heap floor at least as high. *)
End Qz1af7.

Module Qz1af8.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Import Qz1ad6.
Import Qz1ae9 Qz1ae8 Qz1ae6 Qz11fc.
Import Qz1adf Qz1adc Qz1aea Qz1ad9 Qz11fa Qz1ae5 Qz1ab4 Qz95a Qz1ac6 Qz1ab6 Qz65e.
Import Qz1aeb.

(* The parent's log vector owned apart from the success layout cells, at every state with the given memory.
   Weaker than scratch_log_vector: the data may be heap-backed after a grow. *)
Definition parent_log_owned {F}(s:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:=
forall (x:state 64 F),memory x=memory s ->forall hp old fresh warm,
indexed_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
owned_merge_log x parent (parent_log_cells bs tx msg ((old++fresh)++warm) parent).




Lemma parent_log_owned_same {F}(s u:state 64 F)parent bs pl rows n bo arr tx log builder msg fence first:
memory u=memory s ->parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Mu Own x Mx;exact(Own x(eq_trans Mx Mu)). Qed.
End Qz1af8.

Module Qz1af9.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Import Qz1ad6.
Import Qz1ae9 Qz1ae8 Qz1ae6 Qz11fc.
Import Qz1adf Qz1adc Qz1aea Qz1ad9 Qz11fa Qz1ae5 Qz1ab4 Qz95a Qz1ac6 Qz1ab6 Qz65e.
Import Qz1aeb.
Import Qz1aec.
Import Qz1aef Qz40a.
Import Qz1af0.
Import Qz1add.
Import Qz1af8.
Lemma union_entry_floor {F}(s en:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reached incorporate_success_call s (function_body guestFn_htab_union_into) en ->
allocated_through (w2n hp)(globals en).
Proof.
intros M ((Ptr & _ & Limit & _) & _) Visit.
exact(reached_success_cursor s en _ hp M Ptr Limit Visit (proj1(proj2(proj2 collection_observers)))).
Qed.
End Qz1af9.

Module Qz1afa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz46b Qz153 Qzd9 Qz1d Qz1 Qz196 Qz50 Qz843.
Open Scope N_scope.

Import Qz7f Qz2bc Qz352 Qz2f5 Qzd8a.
Local Abbreviation root := incorporate_success_call.
Local Abbreviation union := (function_body guestFn_htab_union_into).
Definition deletion_call := Call (Some(None,None)) (strlit "htab_union_into")
[gas_load (strlit "ev") 136; child_gas_load 136].
Definition named_union (f:funname) := bool_decide (f=strlit "htab_union_into").
Definition union_header (p:prog 64) := match p with
| Dec a One (panLang.Load One (Op Add [Var Local b;_])) (Dec i One _ _) =>
bool_decide (a=strlit "cap" /\ b=strlit "src" /\ i=strlit "i")
| _=>false end.
Definition union_call (p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_union f
| _ => false end.
Definition deletion_site (p:prog 64) := match p with
| Call _ f (panLang.Load One (Op Add [Var Global k;_])::_) =>
named_union f && bool_decide (k=strlit "ev")
| _=>false end.
Definition outside_merge f:=leaves_active f && negb(bool_decide(f=strlit "merge_tx_into_block" \/ f=strlit "incorporate_tx_into_block" \/ f=strlit "process_withdrawals")).
Example deletion_checks :
forallb (declaration_origin union_header named_union) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent union_header (fun _=>false)) (fun _=>true)) (functions guestAst)=true /\
forallb (excluded_entry (fun p=>union_call p && negb(deletion_site p)) outside_merge) (functions guestAst)=true /\
guest_sites deletion_site root=[deletion_call] /\
keeps_key(strlit "ev")leaves_active root=true /\
FLOOKUP guest_table (strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.
Theorem deletion_destination {F}(start en:state 64 F) parent dst :
code start=guest_table -> active_child start parent ->
reached root start union en -> has_word en (strlit "dst") dst ->
exists caller, reached root start deletion_call caller /\ memory en=memory caller /\
memaddrs caller (parent+n2w 136)%w /\ dst=load_table(memory caller)parent 136.
Proof.
intros Code Ev R D. destruct deletion_checks as(Decl & Parents & Closed & Sites & Check & Fn).
destruct(reached_incoming union_header (fun _=>false) named_union Decl Parents
root start en union Code eq_refl eq_refl R eq_refl)
as(site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:union_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(reached_selected _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ Code Check At)) Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller (gas_load(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller (child_gas_load 136))as[src|]eqn:S;[|discriminate].
injection Args as <-.
unfold gas_load in T;cbn[eval]in T;rewrite(gas_address_eval caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word (memory caller)(parent+n2w 136)%w)in T;injection T as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller;split;[exact At|split;[reflexivity|split;[exact Dom|]]].
unfold has_word in D;cbn[locals set_locals]in D.
change (Some(ValWord(load_table(memory caller)parent 136))=Some(ValWord dst))in D.
now injection D.
Qed.
End Qz1afa.

Module Qz1afb.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz46b Qz153 Qzd9 Qz1d Qz1 Qz196 Qz50 Qz843.
Open Scope N_scope.

Import Qz7f Qz2bc Qz352 Qz2f5 Qzd8a.
Import Qz1afa Qz172.
Local Abbreviation root:=incorporate_success_call.
Definition log_count_store:=Store (gas_addr(strlit "ev")96)
(Op Add [gas_load(strlit "ev")96;child_gas_load 96]).
Definition deletion_end:=Seq deletion_call (panLang.Return(Const(n2w 0))).
Definition deletion_part(p:prog 64):=match p with
|Seq (Store _ _) (Seq c _) |Seq c (panLang.Return _) =>deletion_site c
|_=>deletion_site p end.
Example deletion_tail_checks:
forallb (declaration_origin deletion_part (fun _=>false)) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent deletion_part (immediate_mark deletion_part)) (fun _=>true))
(functions guestAst)=true /\
guest_sites (immediate_mark deletion_part) root=[Seq log_while log_loop_tail;log_loop_tail;deletion_end].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
Lemma deletion_parent {F}(start s:state 64 F)p:
code start=guest_table ->reached root start p s ->deletion_part p=true ->
exists q u,reached root start q u /\child_run q u p s /\
(q=Seq log_while log_loop_tail \/q=log_loop_tail \/q=deletion_end).
Proof.
intros Code R Part. destruct deletion_tail_checks as(Decl & Parents & Sites).
destruct(reached_incoming deletion_part (immediate_mark deletion_part) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl R Part)
as(q & u & At & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2:discriminate Bad.
pose proof(reached_selected _ _ _ _ _ Code At Mark)as Found.
rewrite Sites in Found;exists q,u;split;[exact At|split;[exact Edge|]].
destruct Found as[<-|[<-|[<-|[]]]];auto.
Qed.

Theorem deletion_loop_origin {F}(start caller:state 64 F):
code start=guest_table ->reached root start deletion_call caller ->
exists s mid,reached root start (Seq log_while log_loop_tail)s /\
evaluate(log_while,s)=(None,mid) /\evaluate(log_count_store,mid)=(None,caller).
Proof.
intros C R.
assert(E:reached root start deletion_end caller).
{ destruct(deletion_parent start caller _ C R eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;assumption. }
assert(T:exists mid,reached root start log_loop_tail mid /\evaluate(log_count_store,mid)=(None,caller)).
{ destruct(deletion_parent start caller _ C E eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u;split;assumption. }
destruct T as(mid & Tail & Store).
destruct(deletion_parent start mid _ C Tail eq_refl)as(q & u & A & Edge & [->|[->| ->]]);
inversion Edge;subst;exists u,mid;split;[exact A|split;assumption].
Qed.
End Qz1afb.

Module Qz1afc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz4b.
Import Qz1ada Qz1adb Qz10a8 Qz10a7 Qz95b.
Import Qz1adc Qz1add Qz172 Qz461 Qz465 Qz45f Qz460 Qz51 Qz45b Qz482 Qz484 Qz481 Qz953 Qz2f5 Qz352 ProtectedGlobal Qz1a3.
Import Qz1ade.
(* The scratch deletion table can lie below the parent. Growth allocates
   only below scratchStart, so the parent address is unnecessary here. *)
Theorem append_scratch_protected {F}(s t:state 64 F)parent entry cursor rv (P:footprint):
mapped s ->frame_record parent ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
owned_merge_log s parent P ->has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr H Hi Band PubP (l & data & count & cap & Pub & Words & Floor & Head & Pos & Fit & Top & Sep) E Log Run.
pose proof Fr as(Parent & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Size:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(appended_log_header s t parent entry l data cursor count cap rv M H Hi Floor Pos Fit Top ltac:(change(dimword 64)with 18446744073709551616;lia) Size E Log Pub Words Run)as(Header & Count & End & Stored & Grew).
destruct Words as(Base & N & Cap).
assert(Slot:returning_log_slot s l P).
{ apply(log_slot_from_layout s l data cursor count cap P M H Hi Size Fit Base N Cap).
- intros Room a Read [A|A];apply(Sep a Read);[left;exists 8;split;[cbn;auto|exact A]|].
right;rewrite A,word_mul_n2w,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros -> Span a Read [Hdr|[RL RH]];[apply(Sep a Read);now left|];destruct(Band a Read);change(w2n cursor+16*cap<=scratchStart)in Span;lia. }
pose proof(log_append_after_slot s t parent entry l rv P (proj1 M) E Log Pub Slot Run)as Keep.
split;[|exact Keep].
exists l,(if count<?cap then data else cursor),(count+1),(if count<?cap then cap else 2*cap).
split;[unfold gas_cell;rewrite Keep by exact PubP;exact Pub|split;[exact Header|]].
split;[exact Floor|split;[exact Head|split;[destruct(count<?cap);lia|split;[exact Count|split;[exact End|]]]]].
destruct(count<?cap)eqn:Room;[exact Sep|specialize(Grew eq_refl);change(w2n cursor+16*cap<=scratchStart)in Grew].
intros a Read [Hdr|Range];[apply(Sep a Read);now left|destruct(Band a Read);lia].
Qed.

Theorem returned_scratch_traversal {F}(start s t:state 64 F)parent hp (P:footprint):
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->
reached incorporate_success_call start log_while s ->owned_merge_log s parent P ->
evaluate(log_while,s)=(None,t) ->owned_merge_log t parent P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Run.
set(I:=fun u:state 64 F=>owned_merge_log u parent P /\forall a,P a ->memory u a=memory s a).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data (Owned & Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem;split;[exact(owned_log_memory x y parent P Mem Owned)|now rewrite Mem]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At (conj Initial (fun _ _=>eq_refl)) Run Logic.I).
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site (Owned & Keep) Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(append_scratch_protected en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia) Pub Owned Earg Lg Body)as(Post & Cells).
split;[exact Post|intros a Read;rewrite(Cells a Read);apply Keep;exact Read].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz1afc.

Module Qz1afd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Import Qzde9 Qz11f8 Qzd8a.
Import Qz11fa Qz39b Qz67b.
Import Qz6b3 Qz6b5 Qzdeb Qz11fb Qz170a Qz170b Qzdec Qzefc Qzf0a Qz1709 Qz47f Qz1706.
Import Qz10 Qzc Qzef9 Qze5 Qz170c Qz11fc Qzefa.
Import Qzda Qz1216 Qz1211 Qz1ad7 Qz1ad8 Qz479 Qz1963 Qz95c Qz2bc Qz113c.
Import Qz1ad9 Qz4b.
Import Qz1ada Qz1adb Qz10a8 Qz10a7 Qz95b.
Import Qz1adc Qz1add Qz172 Qz461 Qz465 Qz45f Qz460 Qz51 Qz45b Qz482 Qz484 Qz481 Qz953 Qz2f5 Qz352 ProtectedGlobal Qz1a3.
Import Qz1ade.
Import Qz1afc Qz1aea Qz1af6 Qz1ac6 Qz1ab4 Qz40a.
Lemma deletion_log_band {F}(s:state 64 F)parent hp tab ok onodes oo oc size stride:
heap_ptr_at s hp ->deletion_ready s tab ok onodes oo oc size stride ->
scratch_table_order tab ok onodes oo parent stride oc ->
forall a,bounded_deletion_cell s tab a ->
w2n a+8<=w2n hp \/ (scratchStart<=w2n a /\ w2n a<w2n tab+88).
Proof.
intros Hp (keys & nodes & ord & pos & next & root & tag & cap & (O & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
(Low & OEnd & NEnd & KEnd & Tab) a [Header|(ns & c & Small & V & C & Range)].
- right;change(w2n heap_limit)with scratchStart in Hi;lia.
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-;subst c.
destruct Place as[(_ & -> & _ & -> & L & _)|(_ & _ & End & h & H & Bound & _)].
+ right;change(w2n heap_limit)with scratchStart in L;lia.
+ left;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Hp in H;injection H as <-;lia.
Qed.

Definition deletion_log_cells {F}(s:state 64 F)(tab parent:word 64):footprint:=fun a=>
a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/bounded_deletion_cell s tab a.
End Qz1afd.

Module Qz1afe.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Import Qz1ad6.
Import Qz1ae9 Qz1ae8 Qz1ae6 Qz11fc.
Import Qz1adf Qz1adc Qz1aea Qz1ad9 Qz11fa Qz1ae5 Qz1ab4 Qz95a Qz1ac6 Qz1ab6 Qz65e.
Import Qz1aeb.
Import Qz1aec.
Import Qz1aef Qz40a.
Import Qz1af0.
Import Qz1add.
Import Qz1af9 Qz1af6 Qz1c8.
Import Qz1afa.
Import Qz1af8.
Definition parent_deletion_sites {F}(s:state 64 F)bs tx msg items parent:=
let dst:=load_table(memory s)parent 136 in
forall caller,reached incorporate_success_call s deletion_call caller ->
memaddrs caller (parent+n2w 136)%w ->
memory caller (parent+n2w 136)%w=memory s (parent+n2w 136)%w /\
exists keys nodes ord cap size stride,deletion_ready s dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap /\
(forall a,bounded_deletion_cell s dst a ->memory caller a=memory s a) /\
(forall ns,gas_cell s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,lookup_layout_cell bs tx msg items a ->deletion_arrays_clear s dst stride a).
End Qz1afe.

Module Qz1aff.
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
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz113c Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzf1e Qzed4 Qzf0a Qz1706.
Import Qzf23.
Import Qzd91 Qz2e4 Qz152 Qz843 Qz47d.
Import Qz51 Qz11a8 Qz60f.


Import Qz1217 Qz39b Qzf24 Qz11aa Qzf3a.
Import Qz9d3.
Import Qzf4f Qzefc Qze1d Qz1963 Qz969 Qz18a Qz479.
Import Qz1ad6.
Import Qz1ae9 Qz1ae8 Qz1ae6 Qz11fc.
Import Qz1adf Qz1adc Qz1ad9 Qz11fa Qz1ae5 Qz1ab4 Qz95a Qz1ac6 Qz1ab6 Qz65e.
Import Qz1aeb.
Import Qz1aec.
Import Qz1aef Qz40a.
Import Qz1af0.
Import Qz1add.
Import Qz1af9 Qz1af6 Qz1c8.
Import Qz1afa.
Import Qz1afb Qz1afd Qz1afe Qz1aea Qz172 Qz162 Qz4b.
Import Qz1afc Qz1ade.

(* Loop sites in ownership form: the parent's log vector is owned apart from the deletion cells (its data
   may live in the heap after a grow), instead of the scratch-only order data >= dst+88. *)
Definition owned_loop_sites {F}(s:state 64 F)bs tx msg items parent:=
let dst:=load_table(memory s)parent 136 in
owned_merge_log s parent (deletion_log_cells s dst parent) /\
(forall entry,reached incorporate_success_call s (Seq log_while log_loop_tail) entry ->
forall a,outside_refund parent a ->memory entry a=memory s a) /\
exists keys nodes ord cap size stride,deletion_ready s dst keys nodes ord cap size stride /\
scratch_table_order dst keys nodes ord parent stride cap /\
(forall ns,gas_cell s dst 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,lookup_layout_cell bs tx msg items a ->deletion_arrays_clear s dst stride a).

Lemma owned_sites_from_loop {F}(start:state 64 F)parent hp bs tx msg items:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
owned_loop_sites start bs tx msg items parent ->
parent_deletion_sites start bs tx msg items parent.
Proof.
intros M Fr Ev Hp Lim (Own & Pre & keys & nodes & ord & cap & size & stride & R & Order & Arrays);unfold parent_deletion_sites;intros caller Call Dom.
set(dst:=load_table(memory start)parent 136) in *.
set(P:=deletion_log_cells start dst parent).
destruct(deletion_loop_origin start caller (proj1 M) Call)as(entry & mid & At & Loop & Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
pose proof(deletion_log_band start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n heap_limit)with scratchStart in Lim.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Low:forall a,bounded_deletion_cell start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:owned_merge_log entry parent P)by exact(repayment_keeps_owned_log start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a [->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(returned_scratch_traversal start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n heap_limit);exact Lim) Bp
ltac:(left;reflexivity) AL Owned Loop)as(_ & Keep).
assert(Out:forall a,P a ->outside_refund parent a).
{ intros a A i I E;cbn in I;
assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_ & _ & _ & _ & Check & _).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check AT)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|split;[|exact Arrays]]].
intros a A;apply All;now right;right.
Qed.
End Qz1aff.
