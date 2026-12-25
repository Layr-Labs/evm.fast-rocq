From Candidate Require Import ProofBatch0062 ProofBatch0054 ProofBatch0044 ProofBatch0053 ProofBatch0040 ProofBatch0051 ProofBatch0002 ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0006 ProofBatch0012 ProofBatch0039 ProofBatch0072 ProofBatch0010 ProofBatch0063 ProofBatch0071 ProofBatch0055 ProofBatch0035 ProofBatch0001 ProofBatch0070 ProofBatch0013 ProofBatch0056 ProofBatch0069 ProofBatch0024 ProofBatch0021 ProofBatch0057 ProofBatch0059 ProofBatch0023 ProofBatch0036 ProofBatch0011 ProofBatch0030 ProofBatch0041 ProofBatch0029 ProofBatch0025 ProofBatch0042 ProofBatch0028 ProofBatch0022 ProofBatch0027 ProofBatch0014 ProofBatch0009 ProofBatch0058 ProofBatch0003 ProofBatch0034 ProofBatch0032 ProofBatch0045 ProofBatch0038 ProofBatch0061 ProofBatch0048 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0005 ProofBatch0031 ProofBatch0060 ProofBatch0049 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0066 ProofBatch0065 ProofBatch0067 ProofBatch0068 ProofBatch0033 ProofBatch0020 ProofBatch0046 ProofBatch0047.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1700.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qzc0c Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzc08 Qzd60 Qzd5e Qz184 Qz1 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1190 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1695 Qz1696 Qzc06 Qzc08 Qz159 Qz675 Qzd66 Qzd65 Qzde Qz4a Qz1266 Qz4f Qzc0c Qz8c5.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Import Qz1697 Qz16ab Qz1695 Qz16aa Qz1696 Qz16b3 Qz16ff Qz16fd Qz167d Qz158 Qz184 Qzd52 Qze48 Qz4a Qz670 Qzd65.
Definition launch_journal_fields {F}(x:state 64 F)(log:word 64):=
FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
(* P5 head seed: the empty-journal facts needed by rollback_empty_message_entry, carried as one predicate. *)
Definition launch_rollback_seed {F}(x:state 64 F)(tx log address:word 64):=
launch_journal_fields x log /\w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\w2n address+88<=scratchStart /\
gas_cell x tx 32=Word address /\leaf_table_slot x address 24(n2w 0) /\
forall off,List.In off[16;48;64] ->exists tab,gas_cell x tx off=Word tab /\root_known_empty x tab /\w2n tab+88<=scratchStart.
Lemma seed_from_after {F}(m after x:state 64 F) bs pl rows n bo arr tx log builder msg fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning after bs tx msg fence first owns ->active_block_transaction_tables after bs pl rows n bo arr tx log builder ->
empty_rollback_fields after tx log address ->txh_keep m after tx ->txh_keep m x tx ->
memaddrs x=memaddrs after ->launch_journal_fields x log ->
launch_rollback_seed x tx log address.
Proof.
intros Cover Own G(AF & LF & _ & _ & _ & Slot & (Dm & Leaf) & Roots) Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,contained_word tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':contained_word tx 72 a \/journal_header m tx a)
by(destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->gas_cell after tx j=Word tab ->off+8<=88 ->
w2n tab+88<=scratchStart /\gas_cell x tab off=gas_cell after tab off).
{ intros j tab off Ij Gj Off.
destruct(journal_header_layout after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp & _ & Lo & Hi & _).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->contained_word tab 88(tab+n2w o)%w)by(intros o O;unfold contained_word;rewrite frame_slot_offset by lia;lia).
split.
- destruct(header_msg_layout after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own
(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S & _).
rewrite frame_slot_offset in S by lia;lia.
- unfold gas_cell;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->gas_cell x tx off=gas_cell after tx off).
{ intros off O;unfold gas_cell;apply K;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto) Slot ltac:(lia))as(AS & A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p & Gp & Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS & P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty in *;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma seed_low {F}(x y:state 64 F) tx log address:
launch_rollback_seed x tx log address ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
launch_rollback_seed y tx log address.
Proof.
intros((Z & J & C) & AF & LF & AS & Slot & (Dm & Leaf) & Roots) Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->gas_cell y tx off=gas_cell x tx off).
{ intros off O;unfold gas_cell;apply Low;rewrite frame_slot_offset by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold launch_journal_fields;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold gas_cell in *;rewrite Low;[exact Leaf|rewrite frame_slot_offset by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p & Gp & Rp & PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty,gas_cell in *;rewrite Low;[exact Rp|rewrite frame_slot_offset by lia;lia]|exact PS]].
Qed.
End Qz1700.

Module Qz1701.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma opcode_rollback_keys {F}(s t:state 64 F)op fuel r:
mapped s ->has_word s(strlit "op")op ->opcode_effect_check stack_effect fuel op=true ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(checked_opcode_effects dispatcher s P _ stack_effect _ M fuel op s t r Check Arg (reached_root _ _) eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0 (vs & _ & L & _) Call End;pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f (effect_member f Checked))as K.
exact(eq_trans(preserves_key_sound key 7 f K vs p ls rt L (set_locals ls(dec_clock x)) z o C Call) P0).
Qed.
End Qz1701.

Module Qz1702.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Import Qz1701 Qz157a Qz74d ProtectedGlobal.
Example push_rollback_keys_checked:
forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1702.

Module Qz1703.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz16f4 Qz16f2 Qz46c Qz479 Qz473 Qz477.
Local Opaque guest_table guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


(* The child arm keeps rollback_live, given the finish_child callee and placement premises in its activations. *)


End ChildArm.
End Qz1703.

Module Qz1704.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz40 Qz73 Qz1da Qz1b4 Qz1b3 Qz1b0 Qz2e5 Qzf Qz1af Qz1a9 Qz472 Qz470 Qzf46 Qz46f.
Local Opaque guest_table guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y.
(* A frame-invariant J holds along every run_frames prefix, given its finish-select and dispatch steps. *)


(* At each finish selection of a prefix iteration (the state where frame_epilogue is launched), J holds. *)


End RollbackDriver.

Lemma driver_shape:driver=Dec(strlit "go")One(Const(n2w 1))(Seq frame_loop(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma enters_of {F}(u:state 64 F) w:eval u frame_guard=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->enters_loop frame_guard u=true.
Proof.
intros G N C;unfold enters_loop;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
(* Every site reached in run_frames is the driver head, the loop at a prefix state, or inside a prefix iteration. *)
Theorem driver_site_split {F}(s:state 64 F) p a:reached driver s p a ->
(p=driver /\a=s) \/(p=Seq frame_loop(Return(Const(n2w 0))) /\a=initial_frames s) \/p=Return(Const(n2w 0)) \/
(p=frame_loop /\driver_prefix s a) \/
exists x,driver_prefix s x /\enters_loop frame_guard x=true /\reached frame_iteration(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> & Px)|(x & Px & On & Rx)]]]].
+ rewrite driver_shape in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _ |-_=>cbn in H;injection H as <- end.
right;left;split;reflexivity.
+ inversion C;subst.
* right;right;right;left;split;[reflexivity|constructor].
* right;right;left;reflexivity.
+ inversion C.
+ change(child_run(While frame_guard frame_iteration)a0 q u)in C;inversion C;subst.
* right;right;right;right;exists a0;split;[exact Px|split;[eapply enters_of;eassumption|apply reached_root]].
* right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue |-_=>destruct O as[E0|E0];subst end;
[|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(frame_iteration_flow _ _ _ H) end].
eapply prefix_next;[exact Px|eapply enters_of;eassumption|eassumption].
+ right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qz1704.

Module Qz1705.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz1c Qz1b3 Qz46b Qz46c Qz46e Qz46d Qz464 Qz1bc Qz1704.
Local Opaque guest_table guestAst evaluate.
(* A finish selection with done=1 runs frame_epilogue from mid, then either the root arm (which clears go) or the child arm. *)
Theorem finish_branches {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
(has_word fin(strlit "go")(n2w 0) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(root_finish_clears_go ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz1705.

Module Qz1706.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz167d Qz1680 Qz1703 Qz1705 Qz1704 Qz167c Qz1b3 Qz1af Qz1a9 Qz1da Qzf46 Qz1b4 Qzf Qz46c Qz46d.
Local Opaque guest_table guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* The finish-selection step: the root arm stops the loop, the child arm keeps rollback_live. *)


(* Driver-level result: with rollback_live at the run_frames entry, the dispatch steps preserving it, and the child
   premises, rollback_live holds at every finish selection, so every frame_epilogue restore meets the caller obligation. *)


End DriverRollback.
End Qz1706.

Module Qz1707.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze71 Qz15c0.
Import Qzde Qz1312 Qz46c.
Definition exception_packet_frame {F}(s:state 64 F):=exists ev rec,empty_word s /\active_child s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
End Qz1707.

Module Qz1708.
Import Qzddd.
Import Qz159.
Import Qzdbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz6f5 Qze14 Qze11 Qze15 Qzd65 Qzd7b.
Import Qzd7f Qzbfc.
Import Qz1c6 Qz159 Qz321 Qz328 Qz2e9 Qzddd Qz1082 Qz13b2 Qze0 Qz10ff Qz1c7.
Import Qz10d0 Qz88a.
Import Qz15c0 Qz36d Qz36e Qzfc Qzc Qz17a Qz10.
End Qz1708.

Module Qz1709.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz15b3 Qz1120 Qz1149 Qz1119 Qz1103 Qz118d Qz15b5.
Import Qz672 Qz189 Qz1102 Qz631 Qz111e Qz64a Qz673.
Lemma index_with_later_region {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop) b len:
(forall p n,directory_table_piece s hp tab size stride parts p n ->w2n p+n<=w2n b) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (protect_early_region parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (protect_early_region parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo & Nodes & Order) & Keys & Rel & _);unfold table_outside_segment;repeat split;right;lia. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.

Theorem protect_catalog_later_region {F}(s:state 64 F)hp tab parts records zones fence bytes:
catalog_directory s hp tab parts records zones ->
(forall p n,directory_read_piece s hp tab parts records zones p n ->w2n p+n<=w2n fence) ->
(forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->
88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->
let more:=protect_early_region parts fence bytes in
catalog_directory s hp tab more records zones /\catalog_protected_region more records zones fence bytes.
Proof.
intros(H & Name & Base & Bounds & Index & Lists) Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+ intros q n [Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+ split;[exact(index_with_later_region s hp tab 20 24 parts records fence bytes (fun p n P=>Reads p n(or_introl P)) Index)|].
refine(catalog_frame s s hp hp parts more records zones Lists (N.le_refl _) _ (fun q n Q=>or_introl Q) _).
* intros q n Q;exact(proj2(proj2(Bounds q n Q))).
* intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+ intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+ intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End Qz1709.

Module Qz170a.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz1709 Qz6f5 Qz16ac Qz16af Qz189 Qze96 Qz116d Qzc0c Qz1147 Qz15b6 Qz15b5 Qz15b3.
Lemma protected_inside_region parts records zones p n q size:
catalog_protected_region parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->
catalog_protected_region parts records zones q size.
Proof.
intros((b & cap & Known & Lower & Upper) & Recs & Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold segment_apart in *;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold segment_apart in *;lia.
Qed.
Lemma reusable_table_start {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
destruct Layout as((Lo & Nodes & Ord) & Keys & Rel & _);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma warm_header_after_message {F}(s:state 64 F)msg warm:
List.Forall2(represents_block_row s msg)message_access_rows warm ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
forall r,List.In r warm ->w2n msg+176<=w2n(table_address r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
unfold load_table in A,B;unfold gas_cell in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x [<-|[<-|[]]];lia.
Qed.
Theorem warm_catalog_from_later_region {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
catalog_protected_region parts records zones fence (w2n hp-w2n fence) ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
catalog_warm_rows s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _) Ptr Slab A B.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(protected_inside_region _ _ _ _ _ _ _ Slab).
- pose proof(warm_header_after_message s msg ws Warm A B r I);pose proof(reusable_table_start s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End Qz170a.

Module Qz170b.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qzc08 Qz6f5 Qz1394 Qzf0d Qz170a Qz118d Qz107e Qzc09 Qzc0c Qz670 Qzd65 Qze97 Qz378 Qzed2 Qz189 Qz4f Qz1 Qz6a4 Qzd60 Qz184.
Open Scope N_scope.
Definition index_message_separation {F}(s:state 64 F)msg:Prop:=
forall hp index,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->forall b len,instance_segments index b len ->
segment_apart b len msg 176 /\forall warm r p k,List.Forall2(represents_block_row s msg)message_access_rows warm ->
List.In r warm ->reusable_instance_ready s hp r ->instance_segments r p k ->segment_apart b len p k.
Theorem early_index_message_separation {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
index_message_separation s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _) A B hp index Ptr Nm Ri b len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(warm_header_after_message s msg warm Warm A B r In).
pose proof(reusable_table_start s _ r p k R Piece);lia.
Qed.
End Qz170b.

Module Qz170c.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qzc08 Qz6f5 Qz1394 Qzf0d Qz170a Qz118d Qz107e Qzc09 Qzc0c Qz670 Qzd65 Qze97 Qz378 Qzed2 Qz189 Qz4f Qz1 Qz6a4 Qzd60 Qz184.
Open Scope N_scope.
Import Qz170b Qz10c2 Qz10e4 Qzc08 Qzed2.
Lemma bound_warm_member {F}(s:state 64 F)msg hp h warm other r:
List.Forall2(represents_block_row s msg)message_access_rows warm ->
List.Forall2(represents_block_row s msg)message_access_rows other ->
(forall q,List.In q warm ->reusable_instance_ready s hp q) ->
List.In r other ->reusable_instance_ready s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map table_address other r I)as Item.
rewrite <-(bound_row_addresses s msg _ _ T),(bound_row_addresses s msg _ _ B) in Item.
apply in_map_iff in Item as(q & Eq & J).
assert(q=r)by(exact(reusable_address_unique s hp h q r (R q J) Live Eq));now subst.
Qed.
Theorem index_message_separation_from_rows {F}(s:state 64 F)msg hp index warm:
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->
(forall b k,instance_segments index b k ->segment_apart b k msg 176 /\
forall r p n,List.In r warm ->instance_segments r p n ->segment_apart b k p n) ->
index_message_separation s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(reusable_address_unique s h hp ix index (fresh_instance_is_reusable s h ix I)(fresh_instance_is_reusable s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M & W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(bound_warm_member s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qz170c.

Module Qz170d.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qzc08 Qz6f5 Qz1394 Qzf0d Qz170a Qz118d Qz107e Qzc09 Qzc0c Qz670 Qzd65 Qze97 Qz378 Qzed2 Qz189 Qz4f Qz1 Qz6a4 Qzd60 Qz184.
Open Scope N_scope.
Import Qz170b Qz10c2 Qz10e4 Qzc08 Qzed2.
Import Qz170c Qzc06 Qz378 Qze99 Qz662.
Lemma relocated_index_segment {F}(s:state 64 F)(hp:word 64)top r q b k:
instance_ready s top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
instance_segments q b k ->instance_segments r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live) Addr [->|Low] Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
assert(L:exists pos,insertion_table_layout s(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem index_separation_after_relocation {F}(s t:state 64 F)msg hp top old index warm:
index_message_separation s msg ->heap_ptr_at s hp ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address old)) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready t top index ->
table_address index=table_address old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->List.Forall2(represents_block_row t msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->(forall r,List.In r warm ->reusable_instance_ready t top r) ->
index_message_separation t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(index_message_separation_from_rows t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(relocated_index_segment t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M & Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I (Ready r I) S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L & W & Wide & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qz170d.

Module Qz170e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qze99 Qzf0d Qz16af Qz170b Qz170d Qzc08 Qz670 Qzddd Qz159 Qzc09 Qzc0c Qz16ac Qz111f Qz116d Qz114a Qz114b Qz15c5 Qze98 Qz2ac Qz4a Qz18 Qz1e Qz1 Qze97 Qzd60 Qz184 Qz4f Qzc06 Qz1395 Qz114d Qz107e Qzd4 Qzed2 Qzd65 Qz6a8 Qzd5d Qz8c5 Qzd5b Qz6aa Qz6a5 Qz6a4 Qz378 Qz118d Qz1180.
Open Scope N_scope.

Theorem registered_scan_message_field {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
intros OffBound NotAA NotAK M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) Is Region H Stop Al Span G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
destruct Tables as(h & os0 & fs0 & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a C;destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End).
destruct(proj1 Heat)as(Cover & Rows & Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(catalog_pieces_apart s hp dir parts records zones msg 176
(proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rows Zones b k Piece)]. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(instance_span s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a (proj1(Is hp index H Name Ready b k S)) C)]. }
assert(IName:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(index_separation_after_relocation s t msg hp top index index ws0 Is H ltac:(lia) Name Ready IName Ix eq_refl (or_introl eq_refl)
Warm Wt (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _ (or_intror I))))) ].
assert(HeatT:catalog_warm_rows t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _ (or_intror I))))|].
exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Field & Slot)];[now left|right;exists i;split;[exact Field|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Before.
unfold contained_word;assert(i+8<=72)by(cbn in Field;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.

Theorem registered_scan_handler_field {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
apply(registered_scan_message_field s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.


Lemma registered_scan_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation s msg ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
intros M Mem G Dom Byte Owned (Scan & Ix).
pose proof(proj1 Scan)as(hp & old & fresh & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
exact(registered_scan_handler_field s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
M Scan Ix Owned Ptr Top Al (conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz170e.

Module Qz170f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz170e Qz16af Qz170b Qzf0d Qz107e Qz159 Qz4a Qz13ce Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Definition registered_handler_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_handler_registered_scan {F}(start h t:state 64 F) lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns fence (w2n first-w2n fence) ->
registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation h msg ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg) /\
forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(proj1 Heat)as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & _ & MsgEnd & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(registered_scan_handler_field h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
(path_mapped _ _ _ _ M At) Heat Ix Region Ptr Top Al (conj(N.le_refl _)High) (fun k I=>Keys k (or_intror I)) Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz170f.

Module Qz1710.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qz15c0.
Import Qze6b Qz1708.
Import Qz170f Qze6e Qze6d Qz4c4.
Definition scratch_frame {F}(s t:state 64 F) :=
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).



Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.





Theorem push_scratch_frame {F}(s t:state 64 F)ev base sp cap fp top r:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->

evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->scratch_frame s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ split.
* intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* intros a Before;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev Base Sp Cap Room (proj2 Limit) ltac:(lia) Width Run a).
-- left;lia.
-- exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* pose proof(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz1710.

Module Qz1711.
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
Import Qz2ef Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz1710 Qz170f Qzde Qz4a Qz2c8 Qz18 ProtectedGlobal Qz17c Qze89 Qz123e Qz150a Qz4f5 Qz55 Qz1454 Qz64f Qz64e Qz1024 Qz1238 Qze7a Qz1231 Qze78 Qz3e4 Qz1010 Qz31e Qze3 Qz479 Qz17a Qz101f Qz473 Qzd4 Qz314.
Open Scope N_scope.
Definition finish_frame_helpers:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition frame_write(p:prog 64):bool:=match p with
|panLang.Store e _=>match ev_offset e with Some _=>true|None=>false end
|_=>false end.
Local Example helpers_checked:forallb(fun f=>
evm_quiet_fn f && leaves_active f && ev_stores_fit(params f)(ep_bodyof f) &&
checked_frame_control frame_write (arithmetic_reader 5)(ep_bodyof f) &&
forallb(fun k=>globals_check k(routine_keeps_global k 3)(ep_bodyof f))registered_handler_keys)finish_frame_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem finish_helper_frame {F}(x z:state 64 F) f args body ls rt r ev:
member_name finish_frame_helpers f=true ->mapped x ->active_child x ev ->frame_record ev ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Fits) & Checked) & Keys).
pose proof(ep_entry_body x f args body ls rt (proj1 M) Enter)as Name;rewrite <-Name in Fits,Checked,Keys.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros k InK;exact(globals_check_sound k _ (routine_keeps_global_sound k 3)body (proj1(forallb_forall _ _)Keys k InK)en z _ (proj1 M) Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(checked_lexical_frame_control body en P (proj1 M) frame_write (arithmetic_reader 5) _ _ body Checked en z _ (lr0 _ _) Run Logic.I eq_refl).
+ intros q u name actual p locals sh At Here Read (vs & Args & Look & Tick) t v Body Word.
pose proof(lreach_code body en q u (proj1 M) At)as Cu;rewrite Cu in Look.
pose proof(arithmetic_reader_sound 5 name Read vs p locals sh Look (set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+ intros q Good u t o At E End Word;destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[exact Word|].
refine(eq_trans _ Word);refine(misses_words_sound _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ (proj1 M) Enter Active)as Keep.
pose proof(proj2(reached_keeps_key _ _ Closed body en _ _ (proj1 M) Keep (lreach_reached _ _ _ _ At)))as G.
rewrite(ev_offset_eval u e k ev dst Off (eq_trans G Ev) Dst).
apply(frame_words_miss ev a (w2n k)(flatten val) Record).
* rewrite <-LENGTH_length;exact(lexical_ev_store_fits body en u(params f)e e0 k val Fits (Qz1238.entry_sok x f args body ls rt (proj1 M) Enter) At Off Val).
* left;destruct Record;lia.
Qed.

Definition finish_release f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem finish_release_frame {F}(x z:state 64 F) f args body ls rt r:
finish_release f=true ->mapped x ->Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,release_entry f key /\~List.In key registered_handler_keys /\evm_quiet_fn f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(release_body_effect key (set_locals ls(dec_clock x))z mark rv Arg Run)as(G & W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End Qz1711.

Module Qz1712.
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
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Import Qze63 Qz15c0 Qzddd Qz1082.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze71 Qz15c0.
Import Qz1710 Qz170f Qz139d Qz15c4 Qz15bf Qzf0d.
Lemma exception_scratch_frame {F}(s t:state 64 F) child rec err ret:
mapped s ->empty_word s ->active_child s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->scratch_frame s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(exception_frame_keys s t child rec err ret startup_catalog_keys handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
split;[intros k In;apply Keys;cbn in *;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom & Top & _);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.



Lemma scratch_registered_step {F}(p:prog 64)(s t:state 64 F)r
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop) (watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->scratch_frame s t ->evaluate(p,s)=(r,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (Keys & Words) Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_ & _ & Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Qz1712.

Module Qz1713.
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
Import Qz2ef Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz1710 Qz170f Qzde Qz4a Qz2c8 Qz18 ProtectedGlobal Qz17c Qze89 Qz123e Qz150a Qz4f5 Qz55 Qz1454 Qz64f Qz64e Qz1024 Qz1238 Qze7a Qz1231 Qze78 Qz3e4 Qz1010 Qz31e Qze3 Qz479 Qz17a Qz101f Qz473 Qzd4 Qz314.
Open Scope N_scope.
Import Qz2c2 Qz1711 Qze6b Qz3c8 Qz1712 Qz1707 Qz100d Qz17b Qze1.
Inductive finish_action:=finish_free |finish_local |finish_stack |finish_copy |finish_exception |finish_other.
Definition classify_finish f:=
if finish_release f then finish_free else if member_name finish_frame_helpers f then finish_local
else if bool_decide(f=strlit "stack_push") then finish_stack else if bool_decide(f=strlit "memcpy") then finish_copy
else if bool_decide(f=strlit "frame_exception") then finish_exception else finish_other.
Definition finish_copy_layout {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\scratchStart<=w2n d.
Definition finish_exception_layout {F}(x:state 64 F):=exists ev rec,active_child x ev /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Lemma finish_exception_packet {F}(x:state 64 F):empty_word x ->finish_exception_layout x ->exception_packet_frame x.
Proof. intros E(ev & rec & Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition finish_layout {F}(x:state 64 F) f args:=match classify_finish f with
|finish_free=>True
|finish_local=>exists ev,active_child x ev /\frame_record ev
|finish_stack=>exists ev,active_child x ev /\frame_record ev /\writable_stack x ev
|finish_copy=>finish_copy_layout x args
|finish_exception=>finish_exception_layout x
|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_memcpy))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem laid_out_finish_frame {F}(x z:state 64 F) f args body ls rt r:
mapped x ->empty_word x ->Qz81.entry_call x f args body ls rt ->finish_layout x f args ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros M Empty Enter;unfold finish_layout,classify_finish;destruct(finish_release f)eqn:Rel.
{ intros _;exact(finish_release_frame x z f args body ls rt r Rel M Enter). }
destruct(member_name finish_frame_helpers f)eqn:Helper.
{ intros(ev & Ev & Fr);exact(finish_helper_frame x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev & Ev & Fr & base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hi & Lo & Floor & Order).
destruct(stack_push_entry_width x args body ls rt (proj1 M) Enter)as(-> & Width).
exact(push_scratch_frame (set_locals ls(dec_clock x)) z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 M) in Look.
assert(Same:body=function_body guestFn_memcpy).
{ unfold lookup_code in Look;rewrite memcpy_table in Look;destruct(_ && _)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6)_ (proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x)) z r (proj1 M) Run).
- intros a Low;assert(Avoid:memcpy_avoids x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N & Bound & D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(run_memory_cell _ (set_locals ls(dec_clock x)) a (proj1 M)(memcpy_summary x args _ ls rt a (proj1 M) Enter Avoid)
(function_body guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev & rec & Ev & Cur & Fr & Low & Gap) Run Flow.
assert(Quiet:evm_quiet_fn(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return x z _ args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(err & _ & Arg & ->).
exact(exception_scratch_frame (set_locals ls(dec_clock x)) z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Qz1713.

Module Qz1714.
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
Import Qz2ef Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz1710 Qz170f Qzde Qz4a Qz2c8 Qz18 ProtectedGlobal Qz17c Qze89 Qz123e Qz150a Qz4f5 Qz55 Qz1454 Qz64f Qz64e Qz1024 Qz1238 Qze7a Qz1231 Qze78 Qz3e4 Qz1010 Qz31e Qze3 Qz479 Qz17a Qz101f Qz473 Qzd4 Qz314.
Open Scope N_scope.
Import Qz2c2 Qz1711 Qze6b Qz3c8 Qz1712 Qz1707 Qz17b Qze1.

Import Qz1 Qz3ed Qz5d9 Qz100d Qz1713 Qz473.
Local Opaque evaluate guest_table guestAst.
Definition finish_copy_above {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.

Lemma finish_copy_extent {F}(x z:state 64 F) args body ls rt r:
mapped x ->Qz81.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
finish_copy_above x args ->finish_copy_layout x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(quiet_call_finishes_as_return x z (strlit "memcpy") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Run Good)as(v & ->).
destruct En as(vs & Args & Look & _).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),memcpy_table in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:has_word en(strlit "dst")d)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word en(strlit "n")n)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(memcpy_unsigned_limit en z d n v M D Nn Run)as Len.
assert(Fit:copy_frontier d<dimword 64)by(unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(completed_memcpy_length en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.

Lemma classified_copy_name f:classify_finish f=finish_copy ->f=strlit "memcpy".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End Qz1714.

Module Qz1715.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz60c Qz479 Qz5f3 Qz365 Qz81 Qze1 Qz31e Qz477 Qz55 Qz5 Qz1010 Qz73 Qz473 Qz478.


Open Scope N_scope.
Import Qz1483 Qz18 Qz2ac Qze3 Qze50.
Local Opaque evaluate guest_table.


Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Variables (leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args.
Theorem lexical_phrase_check p:invariant_check leaf callee p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Proof.
induction p;cbn[invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|] end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply ProofBatch0068.Qz1483.preserves_lexical_while;[exact same|exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|] end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply ProofBatch0068.Qz1483.preserves_lexical_plain;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply ProofBatch0068.Qz1483.preserves_lexical_bound;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.

End Lexical.

Theorem mapped_lexical_check {F} root(start:state 64 F)(P:state 64 F->Prop) leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P q) ->
(forall q f xs,allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
invariant_check leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0068.Qz1483.preserves_lexical_phrase root start Lift root).
{ refine(lexical_phrase_check root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At (Get x Mx B Live) E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At (Get x Mx B Live) En E Flow). }
intros r t Init E Flow.
exact(Get t (mapped_preserved _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))
(Plan start r t (lr0 _ _) (Pack start M eq_refl Init) E Flow)).
Qed.

Lemma join_lexical_paths {F} root(start:state 64 F) p u q v:
lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End Qz1715.

Module Qz1716.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze7a Qz8c Qz2ac Qz31e Qz5 Qz3 Qze68 Qzea0 Qz16f2 Qz46c Qz479 Qz60c Qz4f5 Qz55 Qz54 Qz473 Qz477 Qze3 Qz1e Qz18 Qz81.
Open Scope N_scope.
Import Qz16f3 Qz1483 Qz1715 Qz1010 Qze50 Qz2ac Qze3 Qze1.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_lexical_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0068.Qz1483.preserves_lexical_phrase root start P h ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads finish_allow)q=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads finish_allow) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_finish_effects:ProofBatch0068.Qz1483.preserves_lexical_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_finish_phrase (finish_test return_handler) _ _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qz1716.

Module Qz1717.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1713 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qz81 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qz17c Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz150a Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_binding_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(ep_bodyof f))journal_binding_keys.
Local Example nonjournal_finish:forallb(fun f=>match classify_finish f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1716 Qz1483 Qz1010 Qz44a.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Qz1717.

Module Qz1718.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1336 Qz1 Qz18 Qz1e Qz3 Qz5 Qz17c Qz2b5 Qz1710 Qz170f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma matched_access_frame {F}(call z:state 64 F) child rv:
mapped call ->has_word call(strlit "child")child ->
snapshot_covers(memory call)child 168 264 ->snapshot_covers(memory call)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->scratch_frame call z.
Proof.
intros M Child Ac St Run;destruct(unchanged_child_rollback call z child rv M Child Ac St Run)as(_ & Words).
split;[|intros;apply Words]. intros k Member.
refine(full_globals_sound k _ (preserves_key_sound k 12) (function_body guestFn_rollback_child_access) _ call z _ (proj1 M) Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Qz1718.

Module Qz1719.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1336 Qz1 Qz18 Qz1e Qz3 Qz5 Qz17c Qz2b5 Qz1710 Qz170f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz131a Qz486 Qze67 Qz8b1 Qzde Qz719 Qz378 Qz4a Qzd4.
Definition empty_merge_input {F}(call:state 64 F)(parent:word 64):=
exists child,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\
exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory call) /\holds(empty_collection child 136 tab 24)(memory call).
Lemma empty_registered_merge {F}(call z:state 64 F) parent rv:
mapped call ->active_child call parent ->frame_record parent ->empty_merge_input call parent ->
evaluate(function_body guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->scratch_frame call z /\gas_cell z parent 216=gas_cell call parent 216.
Proof.
intros M Parent Fr (child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table) Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(empty_child_success_state call z parent child logs tab rv (proj1 M) Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia) Gap LogFit TabFit Logs Table Run)as(G & W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in *;lia);cbn in *;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(scratch_frame_slot_disjoint parent i a Fr);[cbn in I;lia|lia].
- apply(scratch_frame_slot_disjoint parent 96 a Fr);lia.
Qed.
End Qz1719.

Module Qz171a.
Import Base.
Import words.
Import panSem.
Import Qzde Qz4a Qz3c9.
Open Scope N_scope.
Import Qz68.
Definition operand_stack_field(child a:word 64):=exists i,List.In i [8;16;232] /\a=(child+n2w i)%w.
Lemma operand_stack_field_offset child rec a:frame_record child ->w2n rec+104<=w2n child ->
operand_stack_field child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros (_ & Fit & _) Gap (i & I & ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(offset_equal child i j ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq || reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz171a.

Module Qz171b.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz628 Qz1094 Qz1093 Qz11d1 Qz11d3 Qz11d6 Qzc06 Qzc08 Qz657 Qz658 Qz184 Qz14e Qz153 Qz14a Qzd4 Qz54 Qzef Qz65a Qz102b Qz673 Qz670 Qz663 Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1482 Qz11d7 Qz143a Qze97 Qz1458 Qze96.

Lemma reusable_storage_item {F}(s t:state 64 F) hp item index key value:
let r:=table_arrays_at item in let tab:=table_address item in
reusable_instance_ready s hp item ->has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,leaf_table_slot s tab 24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
key=(array_keys r+leaf*n2w(Qzc08.table_stride item))%w /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word value /\
owned_query(table_bytes item)(instance_segments item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(indexed_row_key_owned s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qzc08.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qz171b.

Module Qz171c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz11d2 Qz11d1 Qz11d3 Qz11d4 Qz11d5 Qz11d7 Qz11d6 Qz1094 Qz1093 Qzc08 Qzc06 Qz184 Qz153 Qz14e Qz673 Qz54 Qz1 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81 Qze3.
Open Scope N_scope.

Import Qz11d8 Qz171b Qz143a Qze97 Qz1482 Qz65a.
Import Qzed2.
Import Qz11d9.
Import Qz4f Qz159 Qz119d Qz2ac Qz670 Qz11bf Qz11ba Qz11b3 Qz11b8 Qz11bc.
Import Qze40 Qz6aa Qz1321 Qzf0d Qz8c5 Qzc0c Qzd65.
Definition covers_runtime_lookup {F}(en:state 64 F)bs tx msg owns (X:word 64->N->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->
exists b n,X b n /\contained_word b n a.
End Qz171c.

Module Qz171d.
Import Qzd65.
Import Qz1395.
Import Base Classical.
Import words.
Import panSem.
Import Qze97 Qze99 Qzf0d Qz8c5 Qz159 Qzc0c Qzd60 Qzed2 Qzc08 Qz184 Qz1 Qz6a4 Qz670 Qz10e4 Qzd5d Qz171c Qz1321 Qz15c5 Qzd5b Qz6a8 Qz6aa Qz6a6.
Open Scope N_scope.
Definition all_runtime_rows {F}(en:state 64 F)bs tx msg owns (P:list table_instance->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->
List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem runtime_row_property_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->all_runtime_rows s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
all_runtime_rows t bs tx msg owns X.
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) H Grow Dom Byte Cov Frame.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:reusable_instance_group t stop owns((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(reusable_bound_rows_agree t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(reusable_bound_rows_agree t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(reusable_bound_rows_agree t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem lookup_coverage_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
covers_runtime_lookup t bs tx msg owns X.
Proof.
apply(runtime_row_property_return s t bs tx msg fence first hp stop owns
(fun group=>forall a,lookup_layout_cell bs tx msg group a ->exists b n,X b n /\contained_word b n a)).
Qed.
End Qz171d.

Module Qz171e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz1713 Qz1711 Qz2c8 Qz17a Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.
Import Qz712 Qz131f Qz131e Qz1326 Qz1238 Qz1024 Qzef Qz123e Qz2c2 Qze67 Qze89.
Import alignment.
Import Qz15bd Qz15bc Qz1395 Qz15c5 Qz1321 Qze99 Qze97 Qzed2 Qzc06 Qz1659 Qz131d Qzc08 Qzd5a Qz116d Qz107e Qz1ab Qz11 Qz118d Qz670 Qzdf6 Qz114e Qz4f Qz114a.
Import Qz171d Qzc0c Qzd60 Qz6aa Qz8c5.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition return_area(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst /\(forall hp,heap_ptr_at s hp ->w2n dst+size<=w2n hp) /\
rows_avoid_buffer s bs tx msg owns dst size /\
return_buffer_catalog s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem reused_area_result(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(gas_cell t ev 144=gas_cell s ev 144 /\gas_cell t ev 216=gas_cell s ev 216 /\return_area t dst(w2n cap)) /\(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original).
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(returned_retdata_body_length s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps(function_body guestFn_set_retdata)s)as(k & Work).
destruct(reused_retdata_body s t ev dst cap len rv k (proj1 M) Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia) Run Work)
as(_ & Keys & _ & Keep).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(scratch_frame_slot_disjoint ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables Ptr)as(old & fresh & warm & Block & Tx & Warm & Gr & Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((os++fs)++warm) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
+ destruct(proj1(proj1 G0 r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
+ pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold segment_apart in Far;destruct Far;[right|left];lia. }
assert(C:return_buffer_catalog t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(area_edits_keep_buffer s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top (N.le_refl _) Tables Separated ltac:(lia) _ (Keys _)(Keys _) Dom Byte Outside).
intros h parts records zones idx D Name Ready (Saved & Written & IX) Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i).
{ pose proof Fr as(Floor & Roof & _);change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+ intros h H;unfold heap_ptr_at in Top,H;rewrite Top in H;injection H as <-;exact Fit.
+ split;[|exact C].
exact(runtime_row_property_return s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart dst(w2n cap)b len)
Tables Ptr (N.le_refl _) Dom Byte Separated KeepLookup).
- split;[split|].
+ apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+ destruct C as(h & parts & records & zones & o & f & ix & End & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+ intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem reused_area_step(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(reused_area_result s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Qz171e.

Module Qz171f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz1713 Qz1711 Qz2c8 Qz17a Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.
Import Qz712 Qz131f Qz131e Qz1326 Qz1238 Qz1024 Qzef Qz123e Qz2c2 Qze67 Qze89.
Import alignment.
Import Qz15bd Qz15bc Qz1395 Qz15c5 Qz1321 Qze97 Qzed2 Qzc06 Qz1659 Qz131d Qzc08 Qzd5a Qz116d Qz107e Qz1ab Qz11 Qz118d Qz670 Qzdf6 Qz114e Qz4f Qz114a.
Import Qz171e Qz171d Qz171c Qz118c Qz114b Qz1136 Qz11bf Qzc09 Qz10e4 Qz111f Qze99.

Theorem fresh_registered_return_area {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M (Tables & Catalog) Owned [H Top Al Grow BG TG Dom Byte Older] End Accounts Index.
pose proof Tables as(h & os & fs & ws0 & Ptr & A & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold heap_ptr_at in Top,Hh;rewrite Top in Hh;injection Hh as <-;exact End.
- split.
+ refine(runtime_row_property_return s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart hp size b len)
Tables H (proj1 Grow) Dom Byte _ _).
* intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
right;exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg))).
* intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r & b & len & I & Seg & C)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & Limit);lia.
+ pose proof Catalog as(h & parts0 & records0 & zones0 & o & f & ix & Hh & D0 & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
assert(Rt:instance_ready t top ix).
{ refine(joint_ready_frame s t hp top ix Ready (proj1 Grow) Dom Byte _).
intros b len a Seg In;apply Older;pose proof(instance_span s hp ix b len Ready Seg);unfold contained_word in *;lia. }
refine(transport_growing_packet_catalog s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as <-.
assert(Pieces:forall b n0,directory_read_piece s hp dir parts records zones b n0 ->forall a,contained_word b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(directory_piece_bounds s hp dir parts records zones Dir b n0 Piece);unfold contained_word in *;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply directory_growth_refl|split]].
* exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Top (proj1 Grow)(or_introl eq_refl)Accounts Pieces).
* split.
-- intros b n0 a ((q & length & Known & Lower & Upper) & Far) In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir))) q length Known);unfold contained_word in *;lia.
-- split;[exact Registered|split].
++ intros b len Piece;left;exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len
(directory_read_piece_origin s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++ intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(reusable_address_unique t top top r ix(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ Rt));congruence).
subst r;left;exact(proj2(instance_span s hp ix b len Ready Seg)).
Qed.
End Qz171f.

Module Qz1720.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79 Qz670.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz167d Qz16b5 Qz16b4 Qz378 Qzdb0 Qz14a Qzd2 Qzd87 Qz6f5 Qz17c Qz8f Qz101f Qz18 Qz1ba Qzd52.
Local Opaque guest_table guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:word_heap):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:function_body guestFn_rollback_child_access=Seq(trunc_call 168 264)(Seq(trunc_call 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition access_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qz17c.entry_ok k access_allow)(functions guestAst) &&
Qz17c.keeps_key k access_allow(function_body guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
(* rollback_child_access keeps rollback_live, given the actual placement of the two child tables it truncates:
   each is a journal region whose cells are apart from the witness footprint of the entry state. *)


Import Qz16f6 Qz1522 Qz1524 Qz1321.


(* set_retdata with the smaller witness footprint: the buffer need only miss the rows rollback_live relies on. *)
End Qz1720.

Module Qz1721.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1717 Qz167d Qz1681 Qzd52 Qz8b7 Qzde Qz1710 Qz170f Qz8b1 Qz18 Qz17c Qz2b5 Qz1336 Qz1718 Qz1719 Qz131a Qz712 Qz2c2 Qze67 Qz150a Qz3 Qz5 Qz101f Qz473 Qz1a9 Qz1ba Qzd65 Qz1 Qz378 Qzdde Qz3de Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz8c Qz1e Qz131f Qz131e Qz1326 Qzddd Qz159 Qz4f Qz171f Qz54.

Import Qz16b5 Qz16f6 Qz1720 Qz131d Qzc Qz10.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Qz1721.

Module Qz1722.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1717 Qz167d Qz1681 Qzd52 Qz8b7 Qzde Qz1710 Qz170f Qz8b1 Qz18 Qz17c Qz2b5 Qz1336 Qz1718 Qz1719 Qz131a Qz712 Qz2c2 Qze67 Qz150a Qz3 Qz5 Qz101f Qz473 Qz1a9 Qz1ba Qzd65 Qz1 Qz378 Qzdde Qz3de Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.









End Footprints.
End Qz1722.

Module Qz1723.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1717 Qz167d Qz1681 Qzd52 Qz8b7 Qzde Qz1710 Qz170f Qz8b1 Qz18 Qz17c Qz2b5 Qz1336 Qz1718 Qz1719 Qz131a Qz712 Qz2c2 Qze67 Qz150a Qz3 Qz5 Qz101f Qz473 Qz1a9 Qz1ba Qzd65 Qz1 Qz378 Qzdde Qz3de Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz8c Qz1e Qz131f Qz131e Qz1326 Qzddd Qz159 Qz4f Qz171f Qz54.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.



End Footprints.
End Qz1723.

Module Qz1724.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1713 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qz81 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qz17c Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz150a Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz378 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719 Qz8c.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| matched_access_case child rv:has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
handled_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv))
| empty_merge_case ev rv:active_child s ev ->frame_record ev ->empty_merge_input s ev ->
handled_child_return s (function_body guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
| clear_retdata_case ev rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")(n2w 0) ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| grow_retdata_case ev len cap rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qz1010.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint (s:state 64 F):=wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
| reuse_retdata_case ev len cap dst rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| truncate_child_case child rv:has_word s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=load_table(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
(forall u,evaluate(trunc_call 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=load_table(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
placed_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qz1724.

Module Qz1725.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz167d Qz16f4 Qz1703 Qz16f2 Qz46c Qz46d Qz150a Qz477 Qze3 Qz54 Qz18 Qz3 Qz5 Qz81 Qz479 Qz31e Qze1 Qzd65 Qz8b7 Qzd52 Qz1705 Qz167c Qz1680 Qz1707 Qz1724 Qz1717 Qz1713 Qz3de Qz2c2 Qz1b3 Qz2ac Qz1 Qzd4 Qz1af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End Qz1725.

Module Qz1726.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Import Qz1701 Qz157a Qz74d ProtectedGlobal.
Import Qz1702 Qz1706 Qz1704 Qz167d Qz1703 Qz1705 Qz46c Qz46d Qz167c Qzf46 Qz1b4 Qzf Qz1b0 Qz1da Qz1b3 Qzed.
Definition rollback_priced_dispatch {F}(s:state 64 F):Prop:=exists op ev rec,
eval s frame_opcode_fetch=Some(ValWord op) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec /\
((exists fuel,opcode_effect_check stack_effect fuel op=true) \/95<=w2n op<=127).
Import Qz1725 Qz2c2 Qz3de.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.


End DriverRollback.
End Qz1726.

Module Qz1727.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz1c Qz1b3 Qz46b Qz46c Qz46e Qz46d Qz464 Qz1bc Qz1704.
Local Opaque guest_table guestAst evaluate.
(* A finish selection with done=1 runs frame_epilogue from mid, then either the root arm (which clears go) or the child arm. *)

Import Qz1705.

(* finish_branches keeping the root finish run in the stop branch. *)
Theorem finish_branches_root {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
((has_word fin(strlit "go")(n2w 0) /\evaluate(root_finish,ep)=(None,fin)) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(root_finish_clears_go ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz1727.

Module Qz1728.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz167d Qz16f4 Qz1703 Qz16f2 Qz46c Qz46d Qz150a Qz477 Qze3 Qz54 Qz18 Qz3 Qz5 Qz81 Qz479 Qz31e Qze1 Qzd65 Qz8b7 Qzd52 Qz1705 Qz167c Qz1680 Qz1707 Qz1724 Qz1717 Qz1713 Qz3de Qz2c2 Qz1b3 Qz2ac Qz1 Qzd4 Qz1af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1725 Qz1727 Qz1705.
Import Qz1bc.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

(* reached_finish_step keeping, in the stop branch, the live epilogue state and the root finish run. *)



End ChildArmRoot.
End Qz1728.

Module Qz1729.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import asm.
Import panLang.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.

Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz1673 Qz1671 Qz166d Qz1679 Qz167f Qz167e Qz1560 Qz1551 Qz1556 Qz1566 Qz1466 Qz46d.
Import Qz167c Qz167b Qz166c Qz1663 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd.
Import Qz167d.
Import Qz1684 Qz1681 Qz1680 Qz1683.

Theorem floored_live_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & R & Fl) Hf Kj Kl Kc Bf Af;exists prior;
exact(conj(rollback_live_p_heap x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.

Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P := (fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma floored_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem floored_dispatch_call (s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & _).
exact(floored_live_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
apply(floored_live_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(floored_dispatch_words entry u exception_fn _ (floored_live_frame z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End FlooredDispatch.

Theorem restore_head_live_p {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer Qz1ba.journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.

(* epilogue_live for the floored invariant: the restore keeps the registered tables. *)
Theorem epilogue_floored {F}(mid ep:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped mid ->floored_live mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,mid)=(None,ep) ->floored_live ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(epilogue_exit mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- exact(floored_live_frame mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(floored_live_frame w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior & Rm & Fl);exists prior;split;[|exact Fl].
destruct(rollback_live_p_frame mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qz1729.

Module Qz172a.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz157a Qz74d ProtectedGlobal.
Import Qz1701 Qz1702 Qz1684 Qz1729.

(* The priced stack-effect and PUSH dispatches keep the floored rollback invariant. *)
Theorem floored_stack_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s op).
intros z r Exec Good.
pose proof(opcode_rollback_keys en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Exec.
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction).
destruct(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl Stack)Exec Flow)
as(S & K & W);split;[|exact S].
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r (floored_live_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem floored_push_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s (n2w b)).
intros z r Exec Good.
destruct(push_dispatch_catalog b en z ev rec hp r Range eq_refl M Fr
(startup_stack_data s en ev rec eq_refl Stack) H Max Exec Good)as(S & Keys & Words).
split;[|exact S].
pose proof(push_byte_route b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(dispatch_route _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(full_globals_sound key (preserves_key key 8)(preserves_key_sound key 8)
(Qz74d.push_leaf b) _ en z r (proj1 M) Exec).
cbn[Qz74d.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(floored_live_heap s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qz172a.

Module Qz172b.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Import Qz1701 Qz157a Qz74d ProtectedGlobal.
Import Qz1702 Qz1706 Qz1704 Qz167d Qz1703 Qz1705 Qz46c Qz46d Qz167c Qzf46 Qz1b4 Qzf Qz1b0 Qz1da Qz1b3 Qzed.
Import panLang.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qz15ae Qz15ad Qz15aa Qzf2e Qzf0a Qzf3a Qz3b9.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz17a Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz8f.
Import Qz464 Qz1c Qz64 Qz150 Qz46d Qz40 Qz2e4.
Import Qz1726 Qz1728 Qz1bc Qzf03 Qz15af Qz46e.
Import Qz1725 Qz1727 Qz1705.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The driver return: the rollback invariant at the returned state, or a live epilogue whose root finish reaches the returned frame. *)


End DriverRollbackReturn.
End Qz172b.

Module FlooredDriverReturn.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.
Import Qz1701 Qz157a Qz74d ProtectedGlobal.
Import Qz1702 Qz1706 Qz1704 Qz167d Qz1703 Qz1705 Qz46c Qz46d Qz167c Qzf46 Qz1b4 Qzf Qz1b0 Qz1da Qz1b3 Qzed.
Import panLang.
Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qz15ae Qz15ad Qz15aa Qzf2e Qzf0a Qzf3a Qz3b9.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.

Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz8f.
Import Qz464 Qz1c Qz64 Qz150 Qz46d Qz40 Qz2e4.
Import Qz1726 Qz1728 Qz1bc Qzf03 Qz15af Qz46e.
Import Qz1725 Qz1727 Qz1705.
Import Qz1701 Qz1702 Qz1684 Qz1729.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.

Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz1673 Qz1671 Qz166d Qz1679 Qz167f Qz167e Qz1560 Qz1551 Qz1556 Qz1566 Qz1466 Qz46d.
Import Qz167c Qz167b Qz166c Qz1663 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd.
Import Qz167d.
Import Qz1681 Qz1680 Qz1683.
Import Qz1684 Qz1729 Qz172a Qz172b Qz1727.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The finish step for the floored invariant, with the completed child arm as a premise. *)
Theorem floored_finish_step root(start a b:state 64 F):
mapped start ->reached root start frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached frame_finish_select a child_arm ep ->
P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(finish_branches_root a b Done Run)as(ep & _ & Epi & Br).
pose proof(epilogue_floored a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop & RootRun)|(_ & ArmSite & Arm)];[left;exists ep;exact(conj(mapped_preserved _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

(* The floored rollback invariant across the whole driver; the non-priced dispatches and the completed child arm stay as explicit residuals. *)
Theorem floored_driver_return(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame y=state_frame fin).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y).
{ intros x y E [Px|(ep & fin & Me & Pe & Rr & Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(driver_continuing_invariant P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(iteration_launch_results driver s x y(path_code _ _ (proj1 M) _ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(floored_finish_step driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep & Me & Pe & Rr)|Pf].
+ split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin(strlit "done")(strlit "go")(n2w 0) ltac:(discriminate)(root_finish_clears_go ep fin Rr))as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
+ exact(floored_stack_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body).
+ rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module Qz172d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qz55 Qz54 Qz3 Qz5 Qzc06 Qzc0d Qzc08 Qz184 Qz670 Qz4a Qz17c Qz318 Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qz4e8 Qz2c2 Qzd78 Qzf69 Qz18 Qz2ac Qz8f Qz1d3 Qz23 Qz321 Qz1da Qzde Qzd4 Qz159 Qz1e Qz81 Qze3.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
(* The witness cache (bound h below the scratch arena) only depends on low memory, the ws global and the domain. *)


Example frame_start_ws:forallb(Qz17c.entry_ok(strlit "ws")outside_state_init)(functions guestAst) &&
Qz17c.keeps_key(strlit "ws")outside_state_init(function_body guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
(* frame_start keeps the ws global. *)
Lemma frame_start_keeps_ws {F}(s t:state 64 F) r:code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(run_keeps_key _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>
fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qz1218.callees(ep_bodyof f))a)acc acc) end.
Definition exc_cone:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition exc_allow f:=existsb(fun h=>bool_decide(h=f))exc_cone.
Example exc_cur_cont:forallb(Qz17c.entry_ok(strlit "cur_cont")exc_allow)(functions guestAst) &&
Qz17c.keeps_key(strlit "cur_cont")exc_allow exception_fn=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qz17c.entry_ok(strlit "heap_ptr")exc_allow)(functions guestAst) &&
Qz17c.keeps_key(strlit "heap_ptr")exc_allow exception_fn=true.
Proof. vm_compute;reflexivity. Qed.
(* In the quiet system case, frame_start writes only frame-record cells at or above scratchStart and keeps the heap pointer. *)
Theorem quiet_frame_start_frame {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(frame_start_path _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(quiet_prologue_data s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@memory_globals F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:empty_word st)by(unfold empty_word;rewrite Gst;exact Empty).
pose proof(f_equal(@memory_globals F)Res)as R.
assert(KG:forall key,Qz17c.keeps_key key exc_allow exception_fn=true ->forallb(Qz17c.entry_ok key exc_allow)(functions guestAst)=true ->
FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(run_keeps_key _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+ intros a La.
assert(Act:active_cell st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:handler_outside child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;
repeat destruct I as[<-|I];try contradiction;rewrite frame_slot_offset in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite frame_slot_offset in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(mapped_handler_cell st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_ & _ & Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+ pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+ pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb & Cb & Hb).
destruct(startup_tail_writes before last rec ret Cb Tail)as(Gl & Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_ & Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite frame_slot_offset in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
(* Across frame_start to the first driver head: low memory, the heap pointer, ws and the domain are unchanged. *)
Definition low_same {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\
FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
memaddrs y=memaddrs x /\be y=be x.
End Qz172d.

Module Qz172e.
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
Import Qz710 Qz6b1 Qz81 Qzde Qz2ec Qz67 Qz5 Qz3 Qzd4 Qz1.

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
code s=guest_table ->Qz81.entry_call s(strlit "log_append")args body ls rt ->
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
End Qz172e.

Module Qz172f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz172e Qz6b1 Qz328 Qz321 Qzde Qz2ec Qzd4 Qz67 Qz5 Qz3.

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
End Qz172f.

Module Qz1730.
Import Base.
Import words.
Import panSem.
Import Qz36d Qzd07 Qz172e Qz172f Qzde Qz81 Qz18 Qz55 Qzc Qz10 Qz1da Qz5 Qz3.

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
End Qz1730.

Module Qz1731.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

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
reached depth_prepare en site s ->Qz81.entry_call s f args body ls rt ->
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




Import Qz172f Qz172e.
End Qz1731.

Module Qz1732.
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
Import Qz610 Qz4e8 Qz611.
Import Qz61a Qz36d Qz51 Qz50 Qz10.
Import Parameters.
Import Qze3 Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz771 Qz6f8 Qz5d5 Qz5f7 Qz450 Qz63 Qz8ad.
Import Qzd07 Qze43 Qz3b4.
Import Qz6b4 Qz60f Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz1731 Qzd4 Qzde Qz2ec.







Local Example depth_prepare_keeps_active_pair:
keeps_key(strlit "ev")leaves_active depth_prepare=true /\
keeps_key(strlit "cur_cont")leaves_active depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma preparation_keeps_key_when_returning {F}(u s:state 64 F)key:
code u=guest_table ->
forallb(Qz17c.entry_ok key leaves_active)(functions guestAst)=true ->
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










Import Qzd0b Qzd0a Qz45c.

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
code start=guest_table ->reached Qz1e.entry_call start process_launch_tail x ->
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
End Qz1732.

Module Qz1733.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qz172d Qz1732 Qz3de Qz3d2 Qz4e8 Qz2c2 Qzd78 Qzf69 Qzd4 Qzc0d Qz1e Qz23 Qz18 Qz2ac Qz1da Qz321 Qz3 Qz5 Qz8f Qz1d3 Qz55 Qz54 Qz8ad Qz81 Qz450 Qz6f8 Qz1c6.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
(* Launch-rooted transport: the frame_start call run from the given launch state keeps low memory, heap_ptr, ws and the domain. *)
Theorem launch_start_low {F}(x y:state 64 F) child rec:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->
(quiet_system_message x child \/exists m,gas_cell x child 112=Word m /\continuing_start_case y x m) ->
evaluate(start_call,x)=(None,y) ->low_same x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m & Ptr & C)].
- exact(quiet_frame_start_frame en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(head_start_memory y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm & Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byt & _).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(frame_start_keeps_ws en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
(* Any state with the frame of y (in particular the first driver head after this launch) inherits the transport. *)


(* On the initialized execution, a given launch state supplies every frame-record fact; only the startup case remains. *)


(* The launch-tail run itself starts with that frame_start call. *)
Lemma launch_tail_start {F}(launch t:state 64 F) ret:
evaluate(process_launch_tail,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(driver_tail,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(returning_sequence start_call driver_tail launch t ret eq_refl Run). Qed.
End Qz1733.

Module Qz1734.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qz55 Qz54 Qz3 Qz5 Qzc06 Qzc0d Qzc08 Qz184 Qz670 Qz4a Qz17c Qz318 Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qz4e8 Qz2c2 Qzd78 Qzf69 Qz18 Qz2ac Qz8f Qz1d3 Qz23 Qz321 Qz1da Qzde Qzd4 Qz159 Qz1e Qz81 Qze3.
Import Qz172d Qz1733 Qz167d Qzddd Qze48 Qze97 Qz4f Qzd52.
Local Opaque guest_table guestAst evaluate.
(* P5 head seed: the quiet system frame_start keeps the journal globals and the block/transaction pointers,
   so the rollback invariant at a launch carries to the first driver head. *)
Definition start_key_check(key:mlstring):bool:=
forallb(Qz17c.entry_ok key exc_allow)(functions guestAst) &&Qz17c.keeps_key key exc_allow exception_fn.
Example start_key_checks:start_key_check journal_key=true /\start_key_check(strlit "journal")=true /\
start_key_check(strlit "journal_cap")=true /\start_key_check(strlit "bs")=true /\start_key_check(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_frame_start_key {F}(s t:state 64 F) child rec ret key:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->quiet_system_message s child ->start_key_check key=true ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold start_key_check in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(frame_start_path _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(quiet_prologue_data s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@memory_globals F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@memory_globals F)Res)as R.
assert(KG:forall k,Qz17c.keeps_key k exc_allow exception_fn=true ->forallb(Qz17c.entry_ok k exc_allow)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(run_keeps_key _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb & Cb).
destruct(startup_tail_writes before last rec ret Cb Tail)as(Gl & _).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem launch_start_key {F}(x y:state 64 F) child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
start_key_check key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(quiet_frame_start_key en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End Qz1734.

Module Qz1735.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzd60 Qzd5e Qz1 Qz662.
Import Qz1190 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692.
Import Qzc06 Qzc08 Qz159 Qz675 Qzd66 Qzde Qz1266 Qz4f Qzc0c Qz8c5.
Import Qz1697 Qz16ab Qz1695 Qz16aa Qz1696 Qz16b3 Qz16ff Qz16fd Qz167d Qz158 Qz184 Qzd52 Qze48 Qz4a Qz670 Qzd65.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Import Qz55 Qz54 Qz3 Qz5 Qzc06 Qzc0d Qzc08 Qz184 Qz670 Qz4a Qz17c Qz318 Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qz4e8 Qz2c2 Qzd78 Qzf69 Qz18 Qz2ac Qz8f Qz1d3 Qz23 Qz321 Qz1da Qzde Qzd4 Qz159 Qz1e Qz81 Qze3.
Import Qz172d Qz1733 Qz167d Qzddd Qze48 Qze97 Qz4f Qzd52.
Local Opaque guest_table guestAst evaluate.
Import Qz16fd Qz167a Qz156b Qz1566 Qz1321 Qzd62 Qz1ba Qz1551 Qze48.
Import Qz16fe Qz1471 Qzebc Qz154a Qz1466 Qz1524 Qz1522.
Import Qz172d Qz1732 Qz8ad Qz6f8.
Import Qzc0d Qz150a Qz3dd Qze63 Qz8b4 Qz3c9 Qz3db Qzd78 Qzf69 Qz1d3.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc88 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1214 Qz1213 Qz4 Qz120f.
Import Qz204 Qz8 Qz38c Qz41b.
Import Qz121b.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz17b Qze78.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540 Qz1524.
Import Qz1382 Qz54.
Import Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz11fb Qz1383 Qz1568 Qz1ba.
Import Qz16b5 Qz16b4 Qz167b Qz167d Qz1674 Qz1532 Qz11ab Qz154a Qz1535 Qz153e Qz670 Qzdcb Qz4a Qzddd Qz1321 Qze99.
Import Qz16b6 Qz16b7 Qz16f9 Qz16fa Qz16fc Qzc0d.
Import Qz1700 Qz1734 Qz16ff Qz1733 Qz172d Qz16fd.

(* seed_rollback_live keeping the rollback_live_w witness with no registered storage tables. *)
Lemma seed_rollback_live_w {F}(x:state 64 F) bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
launch_rollback_seed x tx log address ->
exists hp old fresh warm,rollback_live_w x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z & J & C) & AF & LF & _ & Slot & Leaf & Roots).
exact(rollback_empty_message_entry x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia) Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp) end)).
Qed.

(* The launch rollback seed carried across the quiet start call to the first driver head. *)
Lemma launch_seed_head {F}(x y head:state 64 F) child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
launch_rollback_seed x tx log address ->launch_rollback_seed head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj & Cl & Cc & _ & _).
pose proof(launch_start_low x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm & _ & _ & Dom & _).
assert(Sy:launch_rollback_seed y tx log address).
{ apply(seed_low x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(seed_low y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal (@globals 64 F) Fr)).
- exact(f_equal (@memaddrs 64 F) Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal (@memory 64 F) Fr)).
Qed.
End Qz1735.

Module Qz1736.
Import Qz46c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qz15af.
Import Qz1684 Qz1700 FlooredDriverReturn Qz172a Qz1726 Qz1bc Qz46d Qz46e Qzd52 Qz1683 Qz1735 Qz16fd Qzd66 Qze25 Qz8b7.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition beacon_live(x:state 64 F):=floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition beacon_returned(x:state 64 F):=beacon_live x \/
exists ep fin,mapped ep /\beacon_live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame x=state_frame fin.

Lemma beacon_live_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_live x ->beacon_live y.
Proof. exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma beacon_returned_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_returned x ->beacon_returned y.
Proof.
intros E [L|(ep & fin & M & P & Run & Same)];[left;exact(beacon_live_frame x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma beacon_live_init(head:state 64 F) owns:
message_tables_owning head bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->launch_rollback_seed head tx log address ->beacon_live head.
Proof.
intros T Cover Low Seed.
pose proof(narrow_message_tables head bs tx msg fence first owns _ Cover T)as Tables.
destruct(seed_rollback_live_w head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low (N.le_refl _) Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
exists nil;split;[|apply pointer_floor_nil].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma beacon_live_dispatch(a out:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,out) ->beacon_live a ->
(~rollback_priced_dispatch a ->beacon_live out) ->beacon_live out.
Proof.
intros M Body La Other.
destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
- exact(floored_stack_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End Qz1736.

Module Qz1737.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.

Import Qz1682 Qz1736 Qz1729 Qz1684 Qz1594 Qz1726.
Theorem beacon_priced_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_opcode op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call (hp & os & fs & ws & H & A & Max & _) (ev & rec & Fr & Small & Gap & Stack) Live Other.
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(priced_stack_opcode op))as[Price|No];[|exact(Other Miss No)].
assert(Check:counter_route(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(counter_route(n2w(w2n op))=true);apply counter_route_tail.
destruct Tail as[Swap|[Data|[([|] & E)|([|] & E)]]];unfold jump_byte,extended_swap_byte in *;lia. }
destruct(priced_dispatch_footprint s t ev rec hp op (or_introl Price) Fetch M Fr Small Gap Stack H Max Call)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
pose proof(dispatch_counter_frame s t (w2w op) M Fetch Check Call)as J.
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qz1737.

Module Qz1738.
Import Qz8b1.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz167d Qz1671 Qz1680 Qzd52 Qz1ba Qze68 Qze6c Qz8b7 Qzdde.
Import Qz1681 Qze71 Qz2b5 Qz479 Qz1af Qz1bd Qzd4 Qz1 Qze1.

Import Qz1682 Qz1736 Qz1729 Qz1684 Qz1594 Qz1726.

Import Qz15ac Qz15ab Qz701 Qz157d Qz159f Qz15a0 Qze70 Qz8c Qz1737.

(* A short operand prefix can only pop words or mask an address. *)
Lemma operand_counter_check f cost:
operand_binding_price f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qz1682.rollback_counter_keys=true.
Proof.
unfold operand_binding_price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem beacon_reject_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_at s op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(beacon_priced_live s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(priced_stack_at s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev & rec & Fr & Low & Gap & St).
apply(floored_dispatch_call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After s t (w2w op) ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other & Active & Short)].
- assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & message & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)). }
split;[exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(startup_stack(state_frame z)ev rec);now rewrite Same.
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\
forall k,List.In k Qz1682.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl)) Run Good).
- intros x y E (C & K);split;[exact(swap_catalog_data s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & K) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ intros k In;destruct Entry as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound k 7 f(proj1(forallb_forall _ _)(operand_counter_check f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x)) y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack & Keys & Words) & Journal);split;[|exact Stack].
apply(floored_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After en z dispatcher r (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live) Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qz1738.

Module Qz1739.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qz15af.
Import Qzf46.
Definition finish_origin {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre) /\
clock b<=clock pre /\ clock a<=clock pre.

Theorem prefix_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.

(* G survives every iteration. P tracks the running frame and R accepts
   either a running frame or the root epilogue's terminal state. *)
Theorem synchronized_driver_return {F}(s t:state 64 F)rv lower (G P R:state 64 F->Prop):
let L:=fun u=>(G u /\driver_stack_placed u) /\P u in
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,state_frame y=state_frame x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->finish_origin s a b ->L a ->(G b /\R b) /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t /\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y)
by(intros x y E (A & B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E ((A & ev & rec & Fr & Low & Gap & Stack) & B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(prefix_continuing_invariant L (fun x=>G x /\R x) s t rv lower Lf EndFrame Start (conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j (pre & Prefix & On0 & ->) At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time (ex_intro _ pre(conj Prefix(conj On0(conj Frame (conj (N.le_trans _ _ _ ClockBound (N.le_sub_l _ _)) MidClock))))) (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga & ev & rec & Fr & Low & Gap & St) & _). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz1739.

Module Qz173a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz46d Qzf42 Qz46e Qz1b0 Qz464 Qz46b Qz46c Qz2e4 Qzf3d Qz8c Qz1bc Qz1c Qz1b3 Qz1 Qzd4 Qz139c Qzd66 Qzddd Qzd65 Qz8b7 Qz107e Qze40 Qz118e Qz159 Qz2b5 ProtectedGlobal Qz17c Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma framed_root_finish_evaluation {F}(mid fin:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,state_frame ep=state_frame mid /\evaluate(root_finish,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))
by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qz173a.

Module Qz173b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzddd Qzddc Qzd66 Qzd65 Qze40 Qz1194 Qzd64 Qz8b7 Qz107e Qz118e Qz18.
Open Scope N_scope.

Import Qz139c Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0.

(* Pair (account + storage index) version of OwnedCatalogHeapFrame. *)

Theorem owned_catalog_heap_frame_before_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index IndexS.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qz173b.

Module Qz173c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz118f Qzd64 Qz118b Qz118e Qzd65 Qzd66 Qzdf2 Qze40 Qzc08 Qzd5b Qz10e4 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz8b7 Qz8f2 Qzd4 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz139f Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b.

(* Pair (account + storage index) version of OwnedCatalogMessageRecordSet. *)

Theorem owned_catalog_message_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qz173c.

Module Qz173d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13a0 Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173c.

(* Pair (account + storage index) version of OwnedCatalogMessageMarks. *)

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.


Definition query_owned (addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a.



Definition catalog_message_before_pair ceiling(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before_pair s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma catalog_message_before_at_frame_pair ceiling(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_before_pair ceiling s ->catalog_message_before_pair ceiling t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_before_same_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.




Theorem owned_catalog_mark_transaction_before_pair ceiling(s t:state 64 F) addr:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


Theorem owned_catalog_mark_block_before_pair ceiling(s t:state 64 F) addr ret:
mapped s ->catalog_message_before_pair ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_before_pair ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame_pair ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before_pair ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame_pair ceiling fin t Exit(conj Warm Final)).
Qed.


End CatalogMessageMarks.
End Qz173d.

Module Qz173e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz118e Qz118d Qz118b Qz114b Qz114a Qz111f Qz114e Qz1157 Qz1180 Qz107e Qze40 Qz114c Qz10e4 Qzd66 Qzd65 Qzd64 Qz8b7 Qzc08 Qzd5b Qzc06 Qz670 Qz159 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.

Import Qz139a Qz1685 Qz168c Qz168d Qz168e Qz168f Qz1690 Qz1691 Qz1692 Qz1698 Qz1699 Qz169a Qz169b Qz16a0 Qz173b Qz173d.

(* Pair (account + storage index) version of CatalogMessageOutputFrame. *)

Theorem catalog_outside_message_region_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (packet protected:word64) (size bytes:N):
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold heap_ptr_at in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:instance_group s hp owns(os++fs)).
{ apply(same_table_members s hp owns ((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg (Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:table_bindings_frame s t bs 80).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:table_bindings_frame s t tx 72).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf) old fresh
Bo Tx Group (N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H);pose proof(proj1(proj1 Reads) b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
destruct(proj1(proj2 Ix) hp old fresh Ptr Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(IndexReady:instance_ready t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2(proj1 Reads) item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:instance_ready t hp sitem).
{ pose proof SReady as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes sitem) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl) DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(apart_kept s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold heap_ptr_at in H';unfold heap_ptr_at in Top;
rewrite Top in H';injection H' as <-;
destruct(record_groups_agree t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(catalog_reads_before_frame_pair s t hp hp directory parts parts records zones (w2n fence) item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End Qz173e.

Module Qz173f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzddd Qzddc Qzd66 Qzd65 Qze40 Qz1194 Qzd64 Qz8b7 Qz107e Qz118e Qz18.
Open Scope N_scope.

Import Qz139c Qz1691 Qz173b Qz173d Qz173e.
Theorem owned_catalog_heap_frame_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(owned_catalog_heap_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first (w2n fence) owns).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz118e Qz118d Qz118b Qz114b Qz114a Qz111f Qz114e Qz1157 Qz1180 Qz107e Qze40 Qz114c Qz10e4 Qzd66 Qzd65 Qzd64 Qz8b7 Qzc08 Qzd5b Qzc06 Qz670 Qz159 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6aa Qz6a5 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.

Import Qz139a Qz1691 Qz173b Qz173d Qz173e.
Theorem catalog_outside_message_frame_pair {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(catalog_outside_message_region_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176 (w2n first-w2n fence) Cover M Tables C Ptr Top D B Names Index Storage
ltac:(apply Cover;right;auto) Low Low ltac:(lia) Keep).
Qed.
End Qz173f.

Module Qz1740.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qze99 Qzf0d Qz1394 Qze97 Qzc0c Qz184 Qzd4 Qzc06 Qzc08 Qzc09 Qz159 Qz114b Qz118d Qz116d Qz107e Qz18.
Open Scope N_scope.

Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma preserved_bound_rows base specs rows:
List.Forall2(represents_block_row s base)specs rows ->List.Forall2(represents_block_row t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold represents_block_row,leaf_table_slot,gas_cell in *;now rewrite Dom,Mem.
Qed.
Lemma preserved_insert_row hp r:instance_ready s hp r ->instance_ready t hp r.
Proof.
intros(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma preserved_reusable_rows hp owns rows:reusable_instance_group s hp owns rows ->reusable_instance_group t hp owns rows.
Proof.
intro Rows;apply(runtime_group_data_frame s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.

Theorem runtime_catalog_unchanged_data bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->
(forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t) k=FLOOKUP(globals s)k) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys (h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds)
(hp & parts & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads).
assert(PtrKeep:forall p,heap_ptr_at s p ->heap_ptr_at t p).
{ intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply preserved_bound_rows;assumption|apply preserved_reusable_rows;assumption|apply preserved_insert_row;assumption|rewrite Index;assumption].
+ refine(catalog_reads_before_frame s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready (preserved_insert_row _ _ Ready)).
intros;now rewrite Mem.
+ refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte (PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl) _ _).
* apply Keys;right;right;right;left;reflexivity.
* intros;now rewrite Mem.
+ intros r I Case;apply preserved_insert_row,Strong;[exact I|].
unfold gas_cell in Case |- *;now rewrite Mem in Case.
Qed.
End Preservation.
End Qz1740.

Module Qz1741.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz46d Qzf42 Qz46e Qz1b0 Qz464 Qz46b Qz46c Qz2e4 Qzf3d Qz8c Qz1bc Qz1c Qz1b3 Qz1 Qzd4 Qz139c Qzd66 Qzddd Qzd65 Qz8b7 Qz107e Qze40 Qz118e Qz159 Qz2b5 ProtectedGlobal Qz17c Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz173a Qz1740 Qzf0d Qz1394.
Theorem reusable_root_finish {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
has_word s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz46d.epilogue_call,s)=(None,ep) ->state_frame ep=state_frame s) ->
eval s kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling /\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(framed_root_finish_evaluation s t Done Epi Kind Run)as(ep & Frame & Finish).
assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(root_restore_memory _ _ Finish)(f_equal (@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k) Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k [strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(runtime_catalog_unchanged_data s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T & C).
exact(conj T(conj C Mem)).
Qed.
End Qz1741.

Module Qz1742.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Import Qz13d6 Qzde Qz13ce Qz8b1 Qze45 Qz36d Qz4f.
Import Qz13d7 Qz31b Qz141a Qz140e Qzcb8 Qz11e5 Qz10aa Qz1401.
Import Qz142f Qz1430 Qze40 Qz1a9 Qz1b3.
Import Qz1394 Qzf0d.
Import Qz1431 Qz1741 Qz464 Qz8c.
Definition simple_root_finish {F}(s:state 64 F):=
eval s kind_test=Some(ValWord(n2w 1)) /\(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End Qz1742.

Module Qz1743.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qz1576 Qze6e Qz4c4 Qze93 Qz17b Qze6f ProtectedGlobal Qz2c2.
Import Qz1577 Qz173f Qz173d Qz1157.
Import Qz107e Qz8b7 Qzde.
Example stack_helpers_keep_storage_index:
forallb(preserves_key(builder_index_name true)7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_phrase_keeps_storage_index {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
assert(Frame:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(checked_effects_sound stmt s P Frame _ (checked_function_invocation stmt s P Frame stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound (builder_index_name true) 7 f
((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(effect_member f Check))
vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Prior).
Qed.

Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.






End PairedStack.
End Qz1743.

Module Qz1744.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz1651 Qz10e3 Qz1390 Qz6a6.
Definition block_header_floor {F}(s:state 64 F)bs low:=
forall row tab,List.In row(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma bound_row_header {F}(s:state 64 F)bs rows items low:
List.Forall2(represents_block_row s bs)rows items ->
(forall row tab,List.In row rows ->gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab) ->
forall item,List.In item items ->low<=w2n(table_address item).
Proof.
intros P;induction P as[|row item more rest (Slot & _) Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _ (or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t (or_intror Member))|exact Next].
Qed.
Theorem prefix_catalog_read_floor {F}(s:state 64 F)hp bs pl rows n bo arr cell low:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
low<=w2n pl ->w2n bs<=w2n bo ->block_header_floor s bs low ->
forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_ & _ & PEnd & _) & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & Gap & Out & _) & Idx & _).
pose proof Idx as(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
destruct Out as(_ & BoEnd & _).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in Inside;lia.
- pose proof(instance_segment_after_header s hp q R b len Seg)as Bound;unfold contained_word in Inside.
assert(L:low<=w2n(table_address q));[|lia].
destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(bound_row_header s bs _ _ low Rw Headers q In).
+ rewrite Key in Name;injection Name as E;rewrite <-E;lia.
+ apply(Headers account_index_table tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.
Import Qz6a8 Qzc0b Qzd59 Qz1400 Qz1e Qzcc1 Qz5d5 Qz31b Qz2ac Qze3 Qz23 Qz44a Qze1 Qz1655.




Lemma header_floor_frame {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->gas_cell t bs off=gas_cell s bs off) ->
block_header_floor s bs low ->block_header_floor t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite <-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End Qz1744.

Module Qz1745.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz4a Qz50 Qz51 Qz1c Qz1c6 Qzce2 Qz1 Qzcd1 Qzc01 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz8f Qzce3 Qzd1b Qz18 Qz5 Qz55.
Definition ancestor_separated_cell (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_separated_store off e:off<72 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_separated_cell(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma ancestor_separated_if g p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_separated_seq p q:ancestor_separated_cell p ->ancestor_separated_cell q ->ancestor_separated_cell(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.

Lemma ancestor_separated_prefix:ancestor_separated_cell ancestor_prefix.
Proof.
apply ancestor_separated_if;[apply ancestor_separated_seq|apply ancestor_separated_if].
- apply(ancestor_separated_store 56);[reflexivity|intros;eexists;reflexivity].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- apply(ancestor_separated_store 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_separated_return {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_separated_prefix _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.

Lemma history_ancestor_earlier {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(history_ancestor_call,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(memory z target=memory s target);refine(proj2(ancestor_separated_return en z bs (n2w 1) target val B _ _ Body)).
- unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qz1745.

Module Qz1746.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz150 Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz82c Qz378 Qzcaf Qzbb7 Qz41.
Definition input_table_cell (pl arr:word 64)(n:N)(a:word 64):Prop:=
a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n /\(a=(arr+n2w(16*j))%w \/a=tx_length_cell arr j).
Definition input_table_frame (pl arr:word 64)(n:N) (m:word_heap):heap_assertion.
Proof.
refine {|cells:=input_table_cell pl arr n;holds:=fun h=>forall a,input_table_cell pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma input_table_owned_before pl arr (bs:word 64) n:
w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->
forall m,owned_below(input_table_frame pl arr n m)bs.
Proof.
intros P A B m a [->|[->|(j & J & [->| ->])]];unfold tx_length_cell;rewrite frame_slot_offset;pose proof(w2n_lt bs);lia.
Qed.
Lemma input_table_frame_endpoints {F}(s t:state 64 F) pl arr n (bs:word 64):
memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->
decoded_tx_spans s pl bs ->holds(input_table_frame pl arr n (memory s))(memory t) ->
memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs.
Proof.
intros A N Bound (Room & rows & count & R & C & Small & After & Size & Values) Keep.
rewrite A in R;injection R as <-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,input_table_cell pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr & len & P & L & Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End Qz1746.

Module Qz1747.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qz4ff Qzce0 Qz8cb Qzd1b Qz1745 Qzcc3 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Definition after_history_route:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route after_history_route (path_mark[declaration_tail;declaration_tail]block_tx_spine) after_history after_ancestor.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem after_history_transaction_spans {F}(start s t:state 64 F) pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start after_history s ->follows_route after_history_route after_history s after_ancestor t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n pl ->
allocated_through(w2n bs+72)(globals s) ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->decoded_tx_spans s pl bs ->
has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans t pl bs /\allocated_through(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front (hp & Ptr & Low & High) Pl Ntx Count Rows.
pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & _ & <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as <-.
assert(Fresh:evaluate(Qz8c7.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(history_ancestor_call,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached Qz1e.entry_call start Qz8c7.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(fresh_call_block_frame start s b lower M B Hit Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Fresh)as(base & Hp & Ts & Stable & _ & _ & Keep).
unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as <-.
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(history_ancestor_earlier b c bs a Mb (eq_trans Stable Block) ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Anc).
apply Keep;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->).
change(locals b=locals s);destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity. }
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(transport_decoded_spans s c pl bs bs Rows (N.le_refl _));exact Cells|].
destruct(fresh_record_geometry start s b M B Hit Fresh)as(base & stop & _ & _ & Ts' & End & _ & Fit & _).
rewrite Ts in Ts';injection Ts' as <-.
exists stop;split;[|lia].
destruct(ordinary_call_exit _ _ _ _ _ Anc Logic.I)as(vs & body & ls & rt & rv & mid & _ & Look & Run & _ & ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qz2b5.preserves_key_sound (strlit "heap_ptr") 3 (strlit "track_ancestor_access") ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);exact End.
Qed.
End Qz1747.

Module Qz1748.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qzce0 Qz8cb Qzd1b Qz1745 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Import Qzfda Qzcc1 Qzcb8 Qzcc2 Qzcc3 Qz4ff.
Definition system_return_site (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _) _))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem system_continuation_floor {F}(start t:state 64 F) lower site:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(site=after_beacon \/site=after_history) ->reached Qz1e.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at t hp /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros M B U P [->| ->] Site Cut;
eapply(block_record_at_observer system_return_site _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qz1748.

Module Qz1749.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qz4ff Qzce0 Qz8cb Qzd1b Qz1745 Qzcc3 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Import Qz1748 Qzfda Qz1631 Qz1746 Qz1638 Qz1747 Qzcc1 Qzcb8 Qzcc2 Qzd46 Qzcb7.
Definition system_input_rows {F}(s:state 64 F) pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\decoded_tx_spans s pl bs.
Definition system_call_input_frame {F}(start:state 64 F) lower:=forall call (s t:state 64 F) pl bs n arr,
(call=beacon_call \/ call=history_call) ->reached Qz1e.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->system_input_rows s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(input_table_frame pl arr n(memory s))bs ->
holds(input_table_frame pl arr n(memory s))(memory t).

Local Lemma return_system_rows {F}(start:state 64 F) lower call s t pl bs n:
mapped start ->system_call_input_frame start lower ->(call=beacon_call \/call=history_call) ->
reached Qz1e.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "pl")pl ->has_word s(strlit "ntx")(n2w n) ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->n<1073741824 ->
system_input_rows s pl bs n ->allocated_through(w2n bs+72)(globals t) ->system_input_rows t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block & Floor & Count & Rows).
pose proof Rows as(Room & arr & cnt & A & C & Small & After & Size & Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A (input_table_owned_before pl arr bs n Room After Size (memory s)))as Keep.
destruct(input_table_frame_endpoints s t pl arr n bs A Count Bound Rows Keep)as(Ct & Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run);exact Block end.
Qed.
Definition system_pair_route:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route system_pair_route (path_mark[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]block_tx_spine) beacon_call_site after_history.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma table_stops_before_buf {F}(s:state 64 F) rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi & _ & Gap & _ & T);specialize(IH hi T);lia]. Qed.
Theorem initialized_history_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock site ->
reached Qz1e.entry_call start after_history site ->system_call_input_frame start lower ->
exists pl bs n,has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\w2n sponge_frontier<=w2n pl /\n<1073741824 /\system_input_rows site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(route_reaches _ _ _ _ _ Path)as To.
destruct(initialized_beacon_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Visit)
as(pl & bs & bo & n & Block & Nibble & Front & Pl & Ntx & Count & Small & Bo & Before & Fit & Rows & lo & buf & stop & Lo & Stop & _ & End & _ & Tables).
pose proof(table_stops_before_buf s _ _ lo Tables)as Below.
assert(Layout:system_input_rows s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path)as PlT.
pose proof(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path)as NT.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(beacon_call,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(history_call,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached Qz1e.entry_call start history_call_site c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached after_beacon a after_history t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached Qz1e.entry_call start after_beacon a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(path_clock_bound _ _ _ _ Rest);lia).
destruct(system_continuation_floor start a lower after_beacon M (declaration_base _ _ _ D) Prior Saved (or_introl eq_refl) Aroot Acut)as(ba & ha & B1 & H1 & L1).
destruct(system_continuation_floor start t lower after_history M (declaration_base _ _ _ D) Prior Saved (or_intror eq_refl) Root Cut)as(bt & ht & B2 & H2 & L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked)(beacon_call,s)(proj1 Ms) eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) beacon_call_site _ _ _ (proj1 Ms) eq_refl To)),Bo in B2;injection B2 as <-.
destruct(return_system_rows start lower beacon_call s a pl bs n M Calls (or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) First ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia) Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba & Fa & Ca & Ra).
assert(Test:evaluate(choose_history_hash,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit E1) E2))as Mb.
pose proof(read_only_sound _ no_reads_sound _ (proj2(proj2 history_prefix_shape)) b c _ (proj1 Mb) Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:system_input_rows c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(transport_decoded_spans a c pl bs bs Ra (N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(ordinary_call_exit _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,bs,n;split;[unfold has_word;rewrite PlT;exact Pl|split;[unfold has_word;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(return_system_rows start lower history_call c t pl bs n M Calls (or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold has_word;rewrite <-Loc,PlT;exact Pl|unfold has_word;rewrite <-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qz1749.

Module Qz174a.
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
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Definition iteration_input_bounded {F}(s:state 64 F) :=
exists arr n j pl (base:word 64),
has_word s(strlit "ptxs")arr /\has_word s(strlit "i")(n2w j) /\j<n /\
descriptors_below_payload s arr n pl /\guest_arenas s /\heap_ptr_at s base /\w2n pl<=w2n base.
Definition iterator_table {F}(s:state 64 F) arr n pl:=
descriptors_below_payload s arr n pl /\exists hp,heap_ptr_at s hp /\guest_arenas s /\w2n pl<=w2n hp /\w2n arr+16*n<=w2n hp.
End Qz174a.

Module Qz174b.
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
Import extra.
Import Qzbbe Qzb63 Qz82c Qz41 Qze7.
Import asm.
Import lemmas.
Import Qzf Qz32b Qzc5c Qzc56 Qzc5d Qzc64 Qz26 Qze3.
Import Qzc5b Qz3b8 Qz44f.
Definition payload_pointer_decl:=Dec(strlit "ptxs") One (panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]block_tx_spine payload_pointer_decl (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma declared_state {F} k sh e q (s u:state 64 F):
child_run (Dec k sh e q)s q u ->exists v,eval s e=Some v /\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem initial_transaction_pointer {F}(start init:state 64 F):
mapped start ->reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->
exists s,reached Qz1e.entry_call start payload_pointer_decl s /\memory init=memory s /\globals init=globals s /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\
forall pl arr,has_word s(strlit "pl")pl ->gas_cell s pl 32=Word arr ->has_word init(strlit "ptxs")arr.
Proof.
intros M R;destruct(recover_route _ _ _ _ _ _ transaction_pointer_path (proj1 M) R)
as(s & At & p & mid & [= <-] & First & q & last & [= <-] & Second & _ & <-).
destruct(declared_state _ _ _ _ s mid First)as(v & Read & ->).
destruct(declared_state _ _ _ _ _ last Second)as(i & _ & ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as ->.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz174a.
End Qz174b.

Module Qz174c.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1635 Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0 Qzc5e Qzd44 Qz450 Qzd43.
Import Qzcb0 Qzcae Qz378 Qzcaf Qz51 Qz74 Qz150.
Import Qz4ff Qzce0 Qz8cb Qzd1b Qz1745 Qzcc3 Qz8c7 Qze1 Qzc49 Qze3 Qz385.
Import Qz1746 Qz1638 Qz1747 Qzcc1 Qzcb8 Qzcc2 Qzd46 Qzcb7.
Import Qz1749 Qz174a Qz174b.
Definition transaction_pointer_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma transaction_pointer_arenas {F}(start t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start payload_pointer_decl t ->lower<=clock t ->guest_arenas t.
Proof.
intros M B U P Visit Cut;eapply(paired_source_arena transaction_pointer_mark start t payload_pointer_decl lower);try eassumption;try reflexivity.
Qed.
Definition installed_input_array {F}(start:state 64 F) arr n pl:=exists t (bs:word 64),
reached Qz1e.entry_call start payload_pointer_decl t /\has_word t(strlit "pl")pl /\
has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr /\n<1073741824 /\
w2n sponge_frontier<=w2n pl /\w2n pl+136<=w2n bs /\w2n arr+16*n<=w2n bs /\decoded_tx_spans t pl bs.
End Qz174c.

Module Qz174d.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz150 Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1631 Qzc49 Qz17c.
Import Qze1 Qz1256 Qzd3f Qz162f Qzd2a Qz1633 Qz1632 Qz174c Qz174b.
Local Lemma execute_si_digit_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start execute_suffix t ->has_word t(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_digit_order input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_after_digit_workspace input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & _ & Gap & Obj & _).
destruct(ProofBatch0071.Qz1634.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_digit_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qz174d.

Module Qz174e.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Import Qz1050 Qz104f Qz13d2 Qzcae Qz378 Qz3ab Qz74 Qz4fa Qzfc Qz17c Qzfda Qz150 Qz1c Qz4a Qz4a6.
Definition into_first_system(p:prog 64):=forall F(s first:state 64 F) bo frame,
mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->funded_block_frame s bo (w2n bo+88) frame ->
caller_path beacon_site_mark first_system_site first p s ->funded_block_frame first bo (w2n bo+88) frame.
Lemma stopped_caller_state {F} mark target(t:state 64 F) p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma first_system_stops:into_first_system first_system_site.
Proof. intros F s first bo fr M Own Start Path;rewrite <-(stopped_caller_state _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma first_system_seq a b:beacon_site_mark(Seq a b)=false ->
(forall F(s t:state 64 F) bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame) ->
into_first_system b ->into_first_system(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply mapped_preserved;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma factory_prior_store off e:32<=off<88 ->forall F(s t:state 64 F) bo frame,
mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->funded_block_frame s bo(w2n bo+88)frame ->
evaluate(panLang.Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own (Bo & Floor & Held) Run;pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h & _ & Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr (memory s) (memory t));[|exact Held].
intros x X;apply(store_above s t (gas_addr(strlit "bo")off) e (bo+n2w off)%w (w2n bo+32) M (gas_address_eval s _ _ _ Bo));[rewrite frame_slot_offset by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma first_system_factory k n sh args b:into_first_system b ->into_first_system(DecCall n sh(block_factory_name k)args b).
Proof.
intros Next F s first bo fr M Own (Bo & Floor & Held) Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:Qz81.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound |- _=>
destruct(block_factory_frame k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia) Held E)as(Floor' & Held');
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) Call ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (p,en) (proj1 M) Allowed _ _ E)as G;
apply(Next F bound first bo fr (mapped_preserved _ en _ _ E M) Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma builder_keeps_prior:forall F(s t:state 64 F) bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)fr -> evaluate(setup_builder_call,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & _ & L & E & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock s)) mid bo (w2n bo+88) fr rv ltac:(intros x X;pose proof(Own x X);lia) M Live E).
Qed.
Theorem transaction_array_to_first:into_first_system receipt_alloc.
Proof.
repeat first[apply first_system_stops|apply(first_system_factory BlockAllocate)|apply(first_system_factory BlockList)|
apply first_system_seq;[reflexivity|first[apply factory_prior_store;cbn;lia|exact builder_keeps_prior|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Live]|]].
Qed.
Import Qz1653 Qz4ff.
Definition array_to_beacon:=spine_route beacon_site_mark receipt_alloc.
Example array_to_beacon_checked:unique_route array_to_beacon beacon_site_mark receipt_alloc first_system_site /\
spine_check array_to_beacon beacon_site_mark beacon_site_mark receipt_alloc=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem first_system_transaction_array {F}(start first:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start first_system_site first ->lower<=clock first ->
exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w /\
gas_cell first bo 24=panSem.Word array /\w2n bo+88<=w2n array<=w2n heap_limit /\array=heap_next bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start first Route (proj1 M) At)as(pub & Pub & Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(route_reaches _ _ _ _ _ Path)as R.
pose proof(path_clock_bound _ _ _ _ R)as Time.
destruct(timed_transaction_array_publication start pub lower M B U P Pub ltac:(lia))
as(bo & arr & n & hp & _ & G & D & Slot & Gap & Fit & H & Hi & Exact).
set(fr:=word_points_to(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:funded_block_frame pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(transaction_array_to_first F pub first bo fr Mp Own Ready (lexical_prefix _ _ _ _ _ pub first Route Scan (proj1 Mp) Path))as(Bo & Floor & Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End Qz174e.

Module Qz174f.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Import Qz5d5 Qz23 Qz162e Qzbbe.
Import SourceSemantics.
Import Qz150 Qz1634 Qzc62 Qz50 Qzb1d Qzc47.
Import Qz1631 Qzc49 Qz17c.
Import Qze1 Qz1256 Qzd3f Qz162f Qzd2a Qz1633 Qz1632 Qz174c Qz174b.
Import Qzc14 Qz4ff Qz1635 Qz174d.
Fixpoint preserved_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a &&preserved_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b
|_,_=>false end.
Theorem preserved_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
preserved_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(keeps_local_sound _ (_,_) Safe);[eassumption|left;reflexivity].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.

Definition output_to_input_table:=spine_route transaction_pointer_mark output_init.
Local Example pointer_after_output:unique_route output_to_input_table transaction_pointer_mark output_init payload_pointer_decl /\preserved_slot_route(strlit "pl")output_to_input_table output_init=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pointer_after_digit_workspace input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P R);[pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia|].
unfold has_word in Pl|-*;rewrite <- (preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path);exact Pl.
Qed.
Theorem pointer_nibble_before_payload input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start payload_pointer_decl t ->lower<=clock t ->has_word t(strlit "pl")pl ->input_nibble_order start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(recover_route _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
destruct(initialized_output_spans input ctxt s0 k out lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) R)as(p0 & _ & _ & _ & _ & Nibble & _ & Bind & _).
unfold has_word in Pl,Bind;rewrite(preserved_lexical_slot _ _ _ _ _ _ _ Origin Slot (path_code _ _ C _ _ R) Path),Bind in Pl;injection Pl as <-;exact Nibble.
Qed.
End Qz174f.

Module Qz1750.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz31b Qz4a Qz1617 Qz1631.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd1f.
Import Qz1642 Qz1651 Qz1650 Qz1044 Qzd46 Qz1393 Qz1652.
Import Qz1654 Qz15ec.
Import Qz1744 Qzd59 Qzc0b Qz1400 Qzd5d.
Import Qz174d Qz174e Qz1653 Qz3b8 Qz4f9 Qz1c3 Qzc5f Qz4ff Qz13d2 Qzd2a.
Import Qz4a6 Qz174f.
Definition output_to_first:=spine_route beacon_site_mark output_init.
Example beacon_payload_route:unique_route output_to_first beacon_site_mark output_init beacon_call_site /\
preserved_slot_route(strlit "pl")output_to_first output_init=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem beacon_payload_digits input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->digit_workspace_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_after_digit_workspace input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End Qz1750.

Module Qz1751.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz46d Qzf42 Qz46e Qz1b0 Qz464 Qz46b Qz46c Qz2e4 Qzf3d Qz8c Qz1bc Qz1c Qz1b3 Qz1 Qzd4 Qz139c Qzd66 Qzddd Qzd65 Qz8b7 Qz107e Qze40 Qz118e Qz159 Qz2b5 ProtectedGlobal Qz17c Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz173a Qz173f Qz173d Qz1691 Qz2ac Qz15af Qz1742 Qz1576 Qzdde Qz11df Qz1051 Qz17c Qz46e Qzf42 Qz8c Qz1b0 Qz1a9 Qz1b3 Qz1da.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1751.

Module Qz1752.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Local Abbreviation pop_body:=(function_body guestFn_stack_pop).
Definition pop_work_limit:=Eval vm_compute in match block_bound statement_steps pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound statement_steps pop_body=Some pop_work_limit.
Proof. reflexivity. Qed.

(* An empty stack stops this binding before the opcode's continuation. *)
Lemma rejecting_pop_binding_work {F} p(s t:state 64 F)r k:
starts_stack_pop p=true ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->source_work statement_steps p s=Some k ->k<=1+pop_work_limit.
Proof.
intros Check C Empty Run W;unfold starts_stack_pop in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code guest_table (strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite source_work_unfold in W;cbn[work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as <-;change(1<=1+pop_work_limit);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(block_bound_sound _ _ _ pop_work_limit_checked en)as(j & J & Bnd);apply source_work_block in J;rewrite J in W.
pose proof(empty_stack_pop_rejects F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;
injection W as <-;change(1+(j+0)<=1+pop_work_limit);lia.
Qed.
End Qz1752.

Module Qz1753.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Local Opaque evaluate dispatcher guest_table.
Definition rejection_budget (p:prog 64)(n:N):=forall F(s t:state 64 F)r k,
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->finish_or_error r ->source_work statement_steps p s=Some k ->k<=n.

Lemma rejecting_call_budget f args tail ps b rt n:
FLOOKUP guest_table f=Some(ps,(b,rt)) ->rejects_empty_stack b ->rejection_budget b n ->
let call:=panLang.Call(Some(None,None))f args in
rejection_budget(Seq call tail)(1+statement_steps call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as <- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as <- <-;contradiction].
assert(Same:body=b)by(exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in *;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as <- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as <- <-.
fold call in W;rewrite(source_work_unfold statement_steps call)in W;unfold call in W;cbn[work_layer]in W.
unfold call_work in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(source_work_total statement_steps b en)as(j & J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(statement_steps call+(j+0)))=Some k)in W;injection W as <-;change(1+(statement_steps call+(j+0))<=1+statement_steps call+n);lia.
Qed.

Lemma rejecting_decl_budget name sh e body n:
rejection_budget body n ->rejection_budget(Dec name sh e body)(statement_steps(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite source_work_unfold in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as <- <-;contradiction].
rewrite <-source_work_unfold in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in * end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as <- <-.
destruct(source_work_total statement_steps body en)as(j & J);rewrite J in W;injection W as <-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.

Lemma static_check_price {F}(s:state 64 F)k:code s=guest_table ->
source_work statement_steps static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=function_body guestFn_require_not_static).
assert(L:lookup_code guest_table(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply nullary_lookup;vm_compute;reflexivity).
rewrite source_work_unfold in W;cbn[static_check work_layer]in W;unfold call_work in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as <-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in *;destruct(evaluate(body,en))as[[o|]u];[destruct o|];
destruct(block_bound_sound statement_steps body 15 eq_refl en)as(j & J & Cap);apply source_work_block in J;rewrite J in W;injection W as <-;change(1+(j+0)<=16);lia.
Qed.
Lemma rejecting_guard_budget tail n:rejection_budget tail n ->rejection_budget(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(source_work_total statement_steps static_check s)as(j & J);rewrite J in W;pose proof(static_check_price s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as <-;change(1+j<=17+n);lia|].
destruct(guard_call_frame s u None C E)as(Same & _).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(source_work_total statement_steps tail u)as(h & H);rewrite H in W;injection W as <-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qz1753.

Module Qz1754.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Import Qz1752 Qz1753.

Fixpoint rejection_phrase_quote (fuel:nat)(p:prog 64):option N:=
if starts_stack_pop p then Some(1+pop_work_limit)else match fuel with O=>None|S d=>
match p with
|Dec _ _ _ tail=>option_map (N.add(statement_steps p)) (rejection_phrase_quote d tail)
|Seq(panLang.Call(Some(None,None)) f args as call)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end)
then option_map(N.add 17)(rejection_phrase_quote d tail)
else match FLOOKUP guest_table f with Some(_,(b,_))=>option_map(N.add(1+statement_steps call))(rejection_phrase_quote d b)|None=>None end
|_=>None end end.
Local Opaque evaluate dispatcher guest_table starts_stack_pop.
Theorem rejection_phrase_quote_sound fuel:forall p price,rejection_phrase_quote fuel p=Some price ->
rejects_empty_stack p /\rejection_budget p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(starts_stack_pop p)eqn:First.
1,3:intros[= <-];split;[exact(starts_pop_rejects p First)|intros F s t r k C Zero Run _ W;exact(rejecting_pop_binding_work p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B);split;[exact(rejecting_local _ _ _ _ R)|exact(rejecting_decl_budget _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
- apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_static_prefix _ R)|exact(rejecting_guard_budget _ _ B)].
- destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(rejecting_plain_call _ _ _ _ _ _ Fn R)|exact(rejecting_call_budget _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition nested_reject_quote op:=match dispatch_route op dispatcher with
|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem nested_reject_quote_sound {F} op(s t:state 64 F)r k quote:
nested_reject_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold nested_reject_quote in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as <-.
destruct(rejection_phrase_quote_sound 4 leaf n Q)as(Reject & Budget).
destruct(dispatch_route_sound _ _ _ Route s Arg)as(_ & Eq & Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(source_work_total statement_steps leaf s)as(j & J);rewrite J in W;injection W as <-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qz1754.

Module Qz1755.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Import Qz1754.
Definition direct_raise_quote op:option N:=match dispatch_route op dispatcher with
|Some(route,Some(Raise ex e))=>Some(route+statement_steps(Raise ex e))|_=>None end.
Definition empty_dispatch_quote op:=match direct_raise_quote op with
|Some n=>Some n|None=>nested_reject_quote op end.
Local Opaque evaluate dispatcher guest_table.
Lemma direct_raise_quote_sound {F} op(s t:state 64 F)r k quote:
direct_raise_quote op=Some quote ->has_word s(strlit "op")op ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->source_work statement_steps dispatcher s=Some k ->
no_continuation r /\state_frame t=state_frame s /\k=quote.
Proof.
intros Check Arg Run Flow W;unfold direct_raise_quote in Check.
destruct(dispatch_route op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as <-.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Path & Grade);rewrite Path in Run;rewrite Grade in W.
rewrite source_work_unfold in W;cbn[work_layer prefix_grade]in W;injection W as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool;injection Run as <- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem empty_dispatch_quote_sound {F} op(s t:state 64 F)r k quote:
empty_dispatch_quote op=Some quote ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
source_work statement_steps dispatcher s=Some k ->no_continuation r /\state_frame t=state_frame s /\k<=quote.
Proof.
unfold empty_dispatch_quote;destruct(direct_raise_quote op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as <-;destruct(direct_raise_quote_sound op s t r k n D Arg Run Good W)as(No & Frame & ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(nested_reject_quote_sound op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qz1755.

Module Qz1756.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import asm.
Import panLang.
Import Qz8c Qz51 Qz1bc Qz2ca Qz1b4 Qz1af Qz2e4 Qz4a Qz50 Qz464 Qzc Qz10 Qz2e5 Qz1b0 Qz1b9.
Import lemmas.
Import Qz150 Qz185 Qz42 Qz64 Qz40 Qz11.
Definition code_exhausted {F}(s:state 64 F):=exists pc size,
eval s(gas_load(strlit "ev")0)=Some(ValWord pc) /\eval s(gas_load(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma exhausted_frame_selection {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
has_word t(strlit "done")(n2w 1) /\state_frame t=state_frame s /\(k=9 \/k=16 \/k=28).
Proof.
intros(pc & size & Pc & Size & Over) E W.
destruct(choose_frame_step _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)];[split;[apply bind_same|auto]|].
destruct(choose_frame_step _ _ _ _ _ Next J)as[(-> & ->)|(h & More & H & ->)];[split;[apply bind_same|auto]|].
destruct(scoped_step_work _ _ _ _ _ _ _ More H)as(v & z & g & P & Sel & Work & -> & ->).
change(eval s(gas_load(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as <-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in *.
assert(Gr:eval en(Cmp NotLower (Var Local(strlit "pc"))(gas_load(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:has_word en(strlit "pc")pc)by apply bind_same.
assert(B:eval en(gas_load(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _) Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite source_work_unfold in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(assignment_state _ _ _ _ Sel)as(v & [= <-] & ->).
split;[apply leave_word;[discriminate|apply bind_same]|split;[reflexivity|right;right;injection Work as <-;reflexivity]].
Qed.
Theorem exhausted_iteration_cleanup {F}(s t:state 64 F)k:
code_exhausted s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->cleanup_step s t k.
Proof.
intros Ex E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
assert(B:code_exhausted(before_selection s))by(destruct Ex as(pc & size & P & S & Max);exists pc,size;auto).
destruct(exhausted_frame_selection (before_selection s) mid j B Sel J)as(Done & Same & Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qz1756.

Module Qz1757.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import asm.
Import panLang.
Import Qz8c Qz51 Qz1bc Qz2ca Qz1b4 Qz1af Qz2e4 Qz4a Qz50 Qz464 Qzc Qz10 Qz2e5 Qz1b0 Qz1b9.
Import Qz1756.
Lemma stopped_root_tail {F}(u fin:state 64 F) rest:
has_word u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u /\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(frame_loop_enter _ On)as(w & Guard & NZ & _).
cbn[frame_guard eval]in Guard;rewrite Off in Guard;injection Guard as <-;contradiction NZ;reflexivity.
Qed.
End Qz1757.

Module Qz1758.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz1e Qzf5 Qzf3e Qze45 Qz1ba Qz40 Qz1af Qz382 Qz36e Qze03 Qz328 Qzf3f Qzf40 Qz23 Qz5d5 Qz330 Qz2ac Qz897 Qz63 Qz2e0 Qz18.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf41 Qzf3d Qz46d Qz67 Qz4d Qz8c.
Import Qzc Qz10 Qz11 Qz1bc Qz2b Qz80.
Lemma matched_restore_work {F}(s:state 64 F) w:
has_word s (strlit "snap") w -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
source_work statement_steps restore_body s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold has_word in A;rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change (source_work statement_steps (Seq restore_loop (panLang.Return(Const(n2w 0)))) s=Some 7).
assert(E:evaluate(restore_loop,s)=(None,s)).
{ unfold restore_loop;rewrite evaluate_eqn;cbn[evaluate_body];change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n"))) with journal_guard;rewrite G;reflexivity. }
rewrite source_work_unfold;cbn[work_layer];rewrite E.
rewrite <-source_work_unfold.
assert(L:source_work statement_steps restore_loop s=Some 4).
{ unfold restore_loop;rewrite source_work_unfold;cbn[work_layer];unfold Qzf.enters_loop;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import Qz18d Qz167 Qzf42.
Lemma matched_restore_call_work {F}(s t:state 64 F) arg w k:
code s=guest_table -> eval s arg=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->
source_work statement_steps (Call(Some(None,None))(strlit "state_restore")[arg]) s=Some k ->
k=statement_steps (Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & p & ls & sh & rv & z & j & Args & L & Run & J & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
erewrite (matched_restore_work _ w) in J;[now injection J as <-|reflexivity|exact Size].
Qed.

Lemma matched_epilogue_work {F}(s t:state 64 F) w rv k:
code s=guest_table -> eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(function_body guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps (function_body guestFn_frame_epilogue) s=Some k -> k<=22.
Proof.
intros C A Size E W.
cbv [function_body guestFn_frame_epilogue body] in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(returned_seq_grade p _ _ _ _ _ (fun a b v H=>falls_through_sound p eq_refl a b _ H) E W)
as(mid & g & h & Choose & G & End & H & ->)end.
rewrite source_work_unfold in H;injection H as <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite source_work_unfold in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
-
destruct(source_work_total statement_steps (Call(Some(None,None))(strlit "state_restore")[gas_load(strlit "cur_cont")24]) s)as(j & J).
pose proof J as J';rewrite source_work_unfold in J';cbn[work_layer]in J'; unfold gas_load,gas_addr in J'; rewrite J' in G;injection G as <-.
assert(P:j=12) by exact(matched_restore_call_work s mid (gas_load(strlit "cur_cont")24) w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as <-;change(11<=22);lia.
Qed.

Import Qz1b3 Qz1b9 Qz1a9 Qz73 Qz150 Qz1b0 Qz1b4 Qz64 Qz1c.
Lemma matched_root_finish_price {F} (s t:state 64 F) w k:
code s=guest_table -> has_word s (strlit "done")(n2w 1) ->
eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_finish_select,s)=(None,t) -> source_work statement_steps frame_finish_select s=Some k ->
k<=51 /\ has_word t (strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert (On:eval s (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On E W) as (j & Selected & J & K).
destruct (normal_sequence_work _ _ _ _ _ Selected J) as (u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite source_work_unfold in A;injection A as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining B) as (z & c & d & Epi & Cost & Branch & U & ->).
pose proof(matched_epilogue_state _ _ w C Snap Size Epi)as Data.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert (Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(matched_epilogue_work (set_locals ls (dec_clock s)) fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (R:eval start (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change (eval (state_frame start) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert (Ctl:eval start (Cmp Equal (gas_load(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval] in *;rewrite R;reflexivity).
destruct(take_true_grade _ _ _ _ _ _ Ctl Branch U) as (h & Finish & H & ->).
assert (Cz:code start=guest_table) by (change (code fin=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(guest_quote_sound statement_steps 0 root_finish 14 root_finish_quote start h Cz H) as Cheap.
split.
- change (k=4+(1+1+(1+(1+g)+(7+h)))) in K;lia.
- destruct(seq_done _ _ _ _ Finish) as (x & _ & More);destruct(seq_done _ _ _ _ More) as (y & _ & Put).
destruct(assignment_state _ _ _ _ Put) as (v & [= <-] & ->);apply bind_same.
Qed.


Lemma matched_cleanup_root_budget {F} (s t:state 64 F) w k:
code s=guest_table -> eval s (gas_load(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C Snap Size Root (mid & u & j & _ & D & Same & Run & J & End & Which).
assert (Cm:code mid=guest_table) by (change (code (state_frame mid)=guest_table);rewrite Same;exact C).
assert (Sm:eval mid (gas_load(strlit "cur_cont")24)=Some(ValWord w)) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert (Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w)) by
(change (FLOOKUP(globals(state_frame mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert (Rm:eval mid (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))) by
(change (eval (state_frame mid) (gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(matched_root_finish_price mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.

Import Qzf44 Qz464.
Theorem unmodified_root_cleanup_budget {F}(s t:state 64 F) k:
code s=guest_table -> unmodified_root s -> cleanup_step s t k -> 4+k<=86.
Proof.
intros C [K Cases] Step.
assert(R:eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold kind_test in K;cbn [eval] in K.
destruct(eval s(gas_load(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as [Clean|(w & A & B)].
- pose proof(cleanup_root_budget s t k C Clean R Step);lia.
- exact(matched_cleanup_root_budget s t w k C A B R Step).
Qed.
End Qz1758.

Module Qz1759.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz15c4 Qz173a Qz1757 Qz2ca Qz1756 Qz1b9 Qz1af Qz40 Qz1758.
Definition settled_root_entry {F}(s:state 64 F):=
(needs_cleanup s \/code_exhausted s) /\unmodified_root s.
Theorem cleanup_root_trace_result {F}(s t:state 64 F)k:
mapped s ->unmodified_root s ->
(forall u j,evaluate(frame_iteration,dec_clock s)=(None,u) ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->cleanup_step(dec_clock s)u j) ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Kind & Quiet) AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in *.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(unmodified_root_cleanup_budget step u j (proj1 M)(conj Kind Quiet) Cleanup)as Price.
destruct Cleanup as(mid & last & h & Select & Done & Frame & Finish & _ & Last & _).
change(state_frame mid=state_frame s)in Frame.
assert(Cm:code mid=guest_table)by(change(code(state_frame mid)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qz46d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ intros ep Epi;destruct Quiet as[Clean|(w & Snap & Count)].
- apply(clean_epilogue_state mid ep Cm);[change(eval(state_frame mid)(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(matched_epilogue_state mid ep w Cm);[change(eval(state_frame mid)(gas_load(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|
rewrite(f_equal (@globals _ _) Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid kind_test=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x kind_test)Frame)Kind)).
destruct(framed_root_finish_evaluation mid last Done Same Km Finish)as(ep & Ep & Root).
assert(Off:has_word u(strlit "go")(n2w 0)).
{ destruct(normal_decl _ _ _ _ _ _ Iter)as(v & after & [= <-] & Body & ->).
destruct(seq_done _ _ _ _ Body)as(first & Take & Next).
change(evaluate(frame_step_select,before_selection step)=(None,first))in Take;rewrite Select in Take;injection Take as <-.
change(evaluate(frame_finish_select,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as <-.
apply leave_word;[discriminate|exact(root_finish_clears_go ep last Root)]. }
destruct(stopped_root_tail _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem finished_root_trace_result {F}(s t:state 64 F)k:
mapped s ->settled_root_entry s ->frame_trace s t k ->
k<=90 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M (Needs & Unmodified);apply cleanup_root_trace_result;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in *.
destruct Needs as[[H|H]|Ex];[exact(halted_iteration_cleanup step u j H Iter J)| |exact(exhausted_iteration_cleanup step u j Ex Iter J)].
destruct(stopped_iteration_work step u j H Iter J)as(mid & z & h & S & D & Eq & R & W & Last & Cost);exists mid,z,h;auto 10.
Qed.
Theorem finished_root_result {F}(s t:state 64 F)rv k:
mapped s ->settled_root_entry s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
k<=95 /\(state_frame t=state_frame s \/exists ep fin,state_frame ep=state_frame s /\
evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin).
Proof.
intros M Ready Run Work;destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
destruct(finished_root_trace_result (set_var(strlit "go")(ValWord(n2w 1))s) fin j M Ready Trace)as(Bound & [Same|(ep & last & Eq & Root & Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.

Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem finished_root_registered(s t:state 64 F)rv:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->settled_root_entry s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(proj2(finished_root_result s t rv k M Ready Run Work))as[Same|(ep & fin & E & Root & Back)].
- split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep fin Me Owned Room Root (registered_message_frame s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G & W).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qz1759.

Module Qz175a.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Import Qz1755 Qz1b3 Qz1b9 Qz1a9 Qz1b0 Qz1af.
Definition empty_iteration_quote (op:word 64):=option_map (fun j=>44+j+95) (empty_dispatch_quote op).
Theorem empty_iteration_work {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
frame_stopped t /\exists pc (b:word 8) cap,eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
empty_iteration_quote(w2w b)=Some cap /\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(iteration_dispatch_work s t k C Run W)as[Clean|(pc & b & z & j & Pc & Fetch & J & Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price & Price).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in *.
destruct Either as[(rv & E & _)|(ex & h & E & Stopped & Handler & Cost)].
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(empty_dispatch_quote_sound _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold empty_iteration_quote;now rewrite Price|lia]]]].
Qed.
Definition empty_byte_ledger:=
List.map (fun b=>empty_iteration_quote(n2w(N.of_nat b))) (List.seq 0 256).


Definition quoted_max:=List.fold_right(fun (q:option N) n=>match q with Some k=>N.max k n|None=>n end)0.
Definition empty_byte_max:=Eval vm_compute in quoted_max empty_byte_ledger.


Lemma empty_byte_max_checked:quoted_max empty_byte_ledger=empty_byte_max.
Proof. vm_compute;reflexivity. Qed.
Lemma member_quoted_max qs k:List.In(Some k)qs ->k<=quoted_max qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros [E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem empty_byte_price_bound (b:word 8) cap:empty_iteration_quote(w2w b)=Some cap ->cap<=empty_byte_max.
Proof.
intros Price;rewrite <-empty_byte_max_checked;apply member_quoted_max.
unfold empty_byte_ledger;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qz175a.

Module Qz175b.
Import Qz2b5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Import Qz1755 Qz175a Qz1b3 Qz1b9 Qz1a9 Qz1b0 Qz1af Qz2ee Qz3c8.
Theorem empty_dispatch_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof.
intros C Empty Run W Op Byte.
destruct(frame_iteration_split s t k C Run W)as[Clean|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price & Price).
set(site:=frame_call_state(before_selection s)pc)in *.
destruct(frame_call_execution site u _ j C Fetch Call Grade)as(z & g & J & [(rv & E & _)|(ex & h & E & Handler & H & _)]).
- exact(False_rect _ (proj1(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(empty_dispatch_quote_sound _ (dispatch_entry site(w2w b)) z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u ex Cz eq_refl Handler)as(err & ls & v & rv & Id & Arg & Body & Finish).
exists (set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qz175b.

Module Qz175c.
Import Qz175b.
Import Qz2b5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz1595 Qz473 Qz54 Qze70 Qz8c Qz15a0 Qz173.
Import Qz1755 Qz175a Qz1b3 Qz1b9 Qz1a9 Qz1b0 Qz1af Qz2ee Qz3c8 Qze63 Qz2c2 Qz8b1 Qz704 Qzf44 Qz464 Qz17c Qz18.
Theorem empty_iteration_handler {F}(s t:state 64 F)k:
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
(forall pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price) ->
exists en last rv err,state_frame en=state_frame s /\has_word en(strlit "err")err /\
evaluate(exception_fn,en)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof. exact(empty_dispatch_handler s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)exception_fn)
[strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem exception_keeps_matched_root {F}(s t:state 64 F)ev rec err rv w:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->unmodified_root t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(exception_frame_keys s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys & Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & H & _);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(gas_load(strlit "cur_cont")i)=eval s(gas_load(strlit "cur_cont")i)).
{ intros i B No;unfold gas_load;cbn[eval];rewrite(gas_address_eval s _ _ _ Cur),(gas_address_eval t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(band_slot_outside ev rec rec i Gap Fit (or_introl eq_refl) B No))|];reflexivity. }
split;[unfold kind_test;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qz175c.

Module Qz175d.
Import Qz1755.
Import Qz3c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz15c4 Qz173a Qz1757 Qz2ca Qz1756 Qz1b9 Qz1af Qz40 Qz1758.
Import Qz1759 Qz175c Qz175a Qze93 Qz2ee Qz479 Qz8b1.
Definition quoted_entry_byte {F}(s:state 64 F):=forall pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
exists price,empty_dispatch_quote(w2w b)=Some price.
Definition matched_empty_root {F}(s:state 64 F):=exists ev rec w,
active_child s ev /\frame_record ev /\scratchStart<=w2n rec /\empty_word s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev /\
eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\
eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) /\quoted_entry_byte s.

Theorem matched_empty_root_driver {F}(s t:state 64 F)rv k(P:state 64 F->Prop):
mapped s ->matched_empty_root s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,mapped x ->evaluate(root_finish,x)=(None,y) ->P x ->P y) ->
(forall en last err val,state_frame en=state_frame s ->has_word en(strlit "err")err ->
evaluate(exception_fn,en)=(Some(panSem.Return val),last) ->P en ->P last) ->
P s ->k<=99+empty_byte_max /\P t.
Proof.
intros M (ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Kind & Snap & Count & Empty & Byte) Run Work Frame Finish Handler Ps.
destruct(run_frames_trace s t rv k Run Work)as(fin & j & Trace & End & ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Final:forall (a b:state 64 F),mapped a ->P a ->
(state_frame b=state_frame a \/exists ep last,state_frame ep=state_frame a /\evaluate(root_finish,ep)=(None,last) /\state_frame b=state_frame last) ->P b).
{ intros a b Ma Pa [Same|(ep & last & E & Root & Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(state_frame ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+empty_byte_max);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in *.
assert(Um:unmodified_root head).
{ split;[unfold kind_test;cbn[eval];change(eval head (gas_load(strlit "cur_cont")16))with(eval s(gas_load(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(cleanup_step step u j))as[Cleanup|Non].
+ assert(All:forall z n,evaluate(frame_iteration,dec_clock head)=(None,z) ->source_work statement_steps frame_iteration(dec_clock head)=Some n ->cleanup_step(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as <-;injection W as <-;exact Cleanup. }
destruct(cleanup_root_trace_result head fin _ M Um All (frames_stepped head u fin j rest On Iter J Tail))as(B & Ef).
split;[lia|exact(Frame fin t End(Final head fin M (Frame s head eq_refl Ps) Ef))].
+ destruct(empty_iteration_work step u j (proj1 M) Empty Iter J Non Byte)as(Stop & pc & b & cap & Pc & Fetch & Price & Cost).
destruct(empty_iteration_handler step u j (proj1 M) Empty Iter J Non Byte)as(en & last & val & err & Begin & Arg & Body & Last).
change(state_frame en=state_frame s)in Begin.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(mapped_preserved _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Last;exact Ml).
assert(After:unmodified_root last).
{ apply(exception_keeps_matched_root en last ev rec err val w Me);try assumption;
match goal with |- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(state_frame en));rewrite Begin;assumption end end. }
assert(Settled:settled_root_entry u)by(split;[left;right;exact Stop|change(unmodified_root(state_frame u));rewrite Last;exact After]).
destruct(finished_root_trace_result u fin rest Mu Settled Tail)as(Bound & Ef).
pose proof(empty_byte_price_bound b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qz175d.

Module Qz175e.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import Qz1743 Qz173d Qzd65 Qz8b7 Qz1157 Qz173f Qz11df Qz17c.
Import Ast.
Import Qz5 Qz3.
Import Qz3c8.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz175d Qz1759 Qz1bc Qz2e4 Qz8b1 Qz1da Qzdde Qz175a Qz2c2.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End Qz175e.

Module Qz175f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz3c8.
Import Qz1743.
Import Qz2c2.
Import Qzc.
Import Qz10.
Import Qz23.
Import Qz1750.
Import Qz13ac.
Import Qz1393.
Import Qzcb8.
Import Qz5d5.
Import Qze3.

Import Qz3b9.
Import Qz8b1.
Import Qz1660.
Import Qz46d Qzf42 Qz46e Qz1b0 Qz464 Qz46b Qz46c Qz2e4 Qzf3d Qz8c Qz1bc Qz1c Qz1b3 Qz1 Qzd4 Qz139c Qzd66 Qzddd Qzd65 Qz8b7 Qz107e Qze40 Qz118e Qz159 Qz2b5 ProtectedGlobal Qz17c Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz173a Qz173f Qz173d Qz1691 Qz2ac Qz15af Qz1742 Qz1576 Qzdde Qz11df Qz1051 Qz17c Qz46e Qzf42 Qz8c Qz1b0 Qz1a9 Qz1b3 Qz1da.



Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1751 Qz15af Qz2e4 Qz6f5 Qzd4.

(* The tx+40 table floor carried for P5. *)
Definition tx40_floor {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(load_table(memory s)tx 40).

(* placed_beacon_driver_pair with an extra memory predicate Q carried through the driver; the
   original is the instance Q := True. *)




(* placed_beacon_driver_priced with the extra predicate Q; the blob dispatch (opcode 74) keeps Q as a
   separate obligation. *)




Import Parameters.
Import Qz175e Qz175d Qz1759 Qz1576.
(* paired_quoted_driver / paired_settled_driver with the extra predicate Q. *)
End Qz175f.

Module Qz1760.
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
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd Qzcbc.

Import Qzce0 Qz8f3 Qz44f.
Theorem system_marks_operand_word {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 target Above Below);change(memory(state_frame second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(state_frame mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End Qz1760.

Module Qz1761.
Import Qz8f2.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qz1760.
Theorem returning_system_lookup_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(system_marks_operand_word start sys mid mark after second st target lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (ex_intro _ result (conj Final Cont)))))))))).
Qed.
End Qz1761.

Module Qz1762.
Import Qz8f2.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qz1761 Qz13bf Qz1196 Qzcca.
Theorem returning_system_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(returning_system_lookup_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep target ltac:(lia));change(memory(state_frame result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qz1762.

Module Qz1763.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qz158.
Lemma empty_message_access_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->root_known_empty s(load_table(memory s)msg 152) ->
root_known_empty s(load_table(memory s)msg 160) ->
exists other,linked_access_group s hp msg other.
Proof.
intros(h & old & fresh & warm & H & Al & Hi & Bs & Tx & Fence & Msg & Bound & BG & TG & Bl & Tr & W & G & ND & Owned) Heap EA EB.
unfold heap_ptr_at in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
unfold load_table in EA,EB;unfold gas_cell in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qz1763.

Module Qz1764.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Theorem returning_system_wrapper_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(state_frame ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qz1764.

Module Qz1765.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz1763 Qzed3 Qze97 Qz158 Qz6f5 Qz1764.
Definition message_warm_order {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(load_table(memory s)msg 152) /\w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160).
Lemma initialized_message_warm_order input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
message_warm_order wrapper msg.
Proof.
intros D start W U P Time Name;destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D W U P Time Name)
as(a & b & hp & (_ & A) & (_ & B) & _ & Low & Order & _).
unfold message_warm_order,load_table;unfold gas_cell in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma message_warm_order_frame {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->(forall addr,contained_word msg 176 addr ->memory t addr=memory s addr) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Fit Keep;unfold message_warm_order,load_table;rewrite !Keep by(unfold contained_word;rewrite frame_slot_offset by lia;lia);trivial.
Qed.
End Qz1765.

Module Qz1766.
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
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Theorem decoder_before_dispatch_frame {F}(start u:state 64 F):mapped start ->reached Qz1e.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1e.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz81.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
state_frame u=state_frame last /\clock u=clock last.
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached Qz1e.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached Qz1e.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma prior_iteration_invariant init head j:
mapped start ->reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(prefix_loop_path _ _ _ Hist)as Loop.
assert(At:reached Qz1e.entry_call start tx_loop prior)
by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(transaction_iteration_invariant I Frame start lower Decode Body (dec_clock prior) s M Iter H0 Cut).
apply(Frame prior (dec_clock prior) eq_refl);apply (IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem reached_transaction_entry_invariant en:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(reached_transaction_caller_edge start en M Root)as(u & Site & Called & _).
assert(Fen:state_frame en=state_frame u)by(inversion Called;subst;reflexivity).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Called))as Tcall.
destruct(decoder_before_dispatch_frame start u M Site)as(iter & ls & rv & last & At & To & Enter & Run & Fu & Cu).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(prior_iteration_invariant init head j M R Hist T (Seed init R))as Ih.
assert(Rd:reached Qz1e.entry_call start tx_decoder_body(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head (set_locals ls(dec_clock(dec_clock head))) eq_refl Ih))as Iz.
exact(Frame last en (eq_trans Fen Fu) Iz).
Qed.
End Prefix.
End Qz1766.

Module Qz1767.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz2e9 Qz327.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qzce0 Qz8cb Qzd63 Qz10e3 Qz10e0 Qz1393 Qz8c7.
Import Qz1656 Qz383 Qz8de.
Definition represented_rows {F}(s:state 64 F)bs (property:list table_instance->Prop):=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->property items.

Theorem older_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp (property:list table_instance->Prop):
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz8de.older_words s t hp ->
represented_rows s bs property ->gas_cell t bo 24=gas_cell s bo 24 /\represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _)
H Dom Byte Older Sep.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(block_bindings_older s t bs hp items ltac:(lia) ltac:(lia) Dom Older Bl)as Bm.
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(instance_span s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in *;apply Older;lia. }
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl (fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem older_receipt_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz8de.older_words s t hp ->
block_receipt_rows s bs bo arr ->gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof. exact(older_block_rows s t bs pl rows n bo arr c hp (receipt_separated_items bo arr)). Qed.

Definition segments_below (limit:word 64)(items:list table_instance):=
forall r,List.In r items ->forall b bytes,instance_segments r b bytes ->w2n b+bytes<=w2n limit.
Theorem decoder_block_floor {F}(s t:state 64 F) bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz8de.older_words s t hp ->
represented_rows t bs (segments_below hp).
Proof.
intros Cat H D B Mem;refine(proj2(older_block_rows s t bs pl rows n bo arr c hp (segments_below hp) Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_ & _ & (h & j & buf & items & tab & Ptr & _ & _ & _ & _ & _ & Bl & Gr & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(X:xs=items).
{ apply(bound_instance_list_unique s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(instance_span s hp r base len (proj1(proj1 Gr r I)) Seg)).
Qed.

Theorem decoder_receipt_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_receipt_rows s bs bo arr ->
gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(older_receipt_rows s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End Qz1767.

Module Qz1768.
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
Import Qzc57 Qzc5c Qzc56 Qzc59 Qz1392 Qze3 Qzf Qz32b Qz8b8 Qz54 Qz31b.
Import Qz5d5 Qz1766 Qz1656 Qz164a Qz1615 Qz1767 Qz1614 Qz1393.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Definition guarded_transaction_state(s:state 64 F):=mapped s /\ inv s /\ gas_cell s bo 24=gas_cell first bo 24 /\ block_receipt_rows s bs bo arr.
Local Abbreviation guard:=guarded_transaction_state.
Lemma guarded_transaction_frame u v:state_frame v=state_frame u ->guard u ->guard v.
Proof.
intros E (Mu & Iu & Word & Rows);split.
- change(mapped(state_frame v));rewrite E;exact Mu.
- split;[exact(ordinary_request_frame bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(gas_cell(state_frame v) bo 24=gas_cell first bo 24)|change(block_receipt_rows(state_frame v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem guarded_transaction_entry en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(reached_transaction_entry_invariant start lower guard guarded_transaction_frame _ Body en M At Cut Seed).
intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Loop.
End Qz1768.

Module Qz1769.
Import Qz8b7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd64 Qzd5d Qzd5e Qzd60 Qzc08 Qze97 Qz8c5 Qzc0c Qz6aa Qz159 Qze96 Qzc06 Qz670 Qzd5b Qz873 Qz874 Qzd4f Qzd57 Qz3 Qz1 Qz81 Qzefe Qz18 Qzd4 Qz6a5 Qz23 Qz2ac Qzf7 Qz8c Qz4f.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qz8b7.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qze97 Qz672 Qzc07 Qz670 Qz662 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the gap between the state_init key buffer and the block output record: it holds sk_buf, the
   journal, the payload header and the block environment record. Table segments never lie in it:
   prepare_block_instances builds the block rows below block_key_address bs and later segments are
   allocated above bo. A geometric condition on table segments only. *)
Definition environment_gap (bs bo:word 64)(b:word 64)(n:N):Prop:=
b=block_key_address bs /\n=w2n bo-w2n(block_key_address bs).










(* the seed: prepare_block_instances, also placing every block row below block_key_address bs *)



(* growth: an htab_set on a grouped table keeps the gap, through insert_in_table_group on owns plus the gap *)



(* the reader: a ready table whose segments avoid the gap is away from the environment record *)



(* the reusable segment lower bound: every segment of a ready table lies at or above its header,
   so a table whose header is above the environment record is away from it *)
End Qz1769.

Module Qz176a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz31b Qz4a Qz1617 Qz1631.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd1f Qzc0b Qzd59.
Import Qz1656 Qzc0c Qz10e4 Qz1620 Qzc08 Qz6a5 Qzc09 Qz6a6 Qz6aa Qz4f.
Theorem initial_block_receipt_rows {F}(s:state 64 F)bs bo arr:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n bo ->block_receipt_rows s bs bo arr.
Proof.
intros Low (Room & Key & Order) Before hp items Bind Ready.
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Order)as(initial & Fields & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs) bs _ items initial Bind Fields Ready).
intros item I;destruct(ordered_instance_range s _ _ _ item Ordered I)as(stop & _ & Max & R);exact(instance_grow_floor s stop _ item R Max). }
subst items;apply(ordered_receipt_gap _ _ _ _ _ _ Ordered);now left.
Qed.

Theorem beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
sourceBase<=w2n bs /\initial_block_tables first bs /\w2n(block_key_address bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs & _ & _ & Rlo & Rend & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
destruct W as(_ & Owner & _).
change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(state_frame first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as <-.
split;[lia|split;[|lia]].
change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.

Theorem beacon_block_receipt_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
block_receipt_rows first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(beacon_initial_block_rows input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low & Initial & Bound);exact(initial_block_receipt_rows first bs bo arr Low Initial Bound).
Qed.
End Qz176a.

Module Qz176b.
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
Import Qz5 Qz3 Qz81 Qz18 Qz1e Qz2ac Qzf7 Qze3 Qz4a6 Qzc5c Qz1050 Qz1c7 Qz1c2 Qz3b8 Qze0 Qz55 Qz4fa Qz56.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition systems_to_loop:=spine_route block_tx_spine first_system_site.
Example systems_loop_route:unique_route systems_to_loop block_tx_spine first_system_site (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem systems_before_loop {F}(start initial:state 64 F):
mapped start ->reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists first,reached Qz1e.entry_call start first_system_site first /\
follows_route systems_to_loop first_system_site first (Seq tx_loop tx_loop_tail)initial.
Proof. intros M At;exact(recover_route _ _ _ _ start initial systems_loop_route (proj1 M) At). Qed.
Import Qz4fa Qz56.
Definition early_fresh:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition early_ancestor:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition early_system(p:prog 64):=match p with panLang.Call(Some(None,None)) f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition before_loop_effect(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f []=>bool_decide(f=strlit "state_fresh_tx")
|panLang.Call(Some(None,None)) f [Const n]=>bool_decide(f=strlit "track_ancestor_access") && bool_decide(n=n2w 1)
|panLang.Call(Some(None,None)) f [_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction")
|_=>false end.
Lemma classify_loop_effect p:before_loop_effect p=true ->p=early_fresh \/p=early_ancestor \/early_system p=true.
Proof.
destruct p;try discriminate;unfold before_loop_effect;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate;
intros Check;repeat match type of Check with _ && _=true=>apply andb_true_iff in Check as[Check Num] end;
try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>loop_prefix_check q
|Seq a b=>(read_only no_reads a ||before_loop_effect a) && loop_prefix_check b
|_=>false end.
Example system_effects_checked:
spine_check systems_to_loop block_tx_spine block_tx_spine first_system_site=true /\loop_prefix_check first_system_site=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma loop_prefix_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,before_loop_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->loop_prefix_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End Qz176b.

Module Qz176c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz1393 Qz1391 Qz1610 Qzd41 Qz1611 Qzd1d Qzd1b Qz1c2 Qz173 Qzc14 Qzd4 Qz159 Qz4a Qz1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qze1 Qz81 Qze3 Qz31b Qz5d5 Qz8b8 Qz8f5 Qzd57 Qzd1f Qz3ab Qz1612 Qz116d Qz111f Qz1147 Qz54 Qzce3 Qz679 Qz8f Qz890 Qz44a Qzcc3 Qzcc2 Qzcc1 Qz8c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1656 Qz1391 Qz1767 Qz1620 Qz6aa Qzc09 Qzc0c Qz10e4 Qzc08 Qzd60 Qzd5b Qz10e0 Qz10e3 Qz670 Qz378.
Lemma sparse_frame_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H Dom Byte Keep Sep.
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ eapply (ProofBatch0066.Qz1391.keep_block_slots s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:instance_group t hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp hp _ items Group (N.le_refl _) Dom Byte).
intros q b len a In S (Lo & Hi).
pose proof(instance_span s hp q b len (proj1(proj1 Group q In)) S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len (or_introl(conj eq_refl eq_refl)) S)as Apart.
unfold segment_apart in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique t top hp bs _ xs items Slots BindT Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.




Theorem ancestor_block_rows {F}(s t:state 64 F)bo arr pl rows n bs cell property:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->represented_rows s bs property ->represented_rows t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(sparse_frame_block_rows s (set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem ancestor_receipt_rows {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof. exact(ancestor_block_rows s t bo arr pl rows n bs cell (receipt_separated_items bo arr)). Qed.
End Qz176c.

Module Qz176d.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.
Import words.
Import panProps.
Import Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Import Qz32b.
Import Qz18 Qz63 Qz76.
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
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz32b.
Import Qz42.
Import Qz4f9 Qz318 Qz4a6 Qz3b7 Qz3b8 Qz44a.

(* Determinism of lexical routes. *)
Fixpoint psize(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>S(psize a+psize b)
|Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a)
|_=>1 end.
Definition body_differs f(b:prog 64):bool:=match FLOOKUP guest_table f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a
|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b
|conditional_yes::r,If _ a _=>route_distinct r a
|conditional_no::r,If _ _ b=>route_distinct r b
|declaration_tail::r,Dec _ _ _ b=>route_distinct r b
|binding_tail::r,DecCall _ _ f _ b=>body_differs f b &&route_distinct r b
|_,_=>false end.
Lemma entry_call_det {F}(s:state 64 F) f args b1 ls1 rt1 b2 ls2 rt2:
Qz81.entry_call s f args b1 ls1 rt1 ->Qz81.entry_call s f args b2 ls2 rt2 ->b1=b2 /\ls1=ls2 /\rt1=rt2.
Proof. intros(v1 & A1 & L1 & _)(v2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma entry_body_differs {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz81.entry_call s f args b ls rt ->body_differs f b=false.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold body_differs.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|];[|discriminate L].
destruct(_ && _)%bool;[injection L as -> _ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma step_seq_first {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma step_seq_second {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma step_dec {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as <-;reflexivity.
Qed.
Lemma step_if {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma step_bind {F} k sh f args q(s u1 u2:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,Qz81.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1 & l1 & r1 & v1 & z1 & E1 & V1 & ->).
destruct(L _ R2)as(b2 & l2 & r2 & v2 & z2 & E2 & V2 & ->).
destruct(entry_call_det _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- & _).
rewrite V1 in V2;injection V2 as <- <-;reflexivity.
Qed.
Strategy opaque [body_differs].
Theorem follows_det {F} ds:forall p(s t1 t2:state 64 F) q,code s=guest_table ->route_distinct ds p=true ->
follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_ & <-);destruct F2 as(_ & <-);reflexivity|].
destruct F1 as(b1 & u1 & D1 & R1 & T1);destruct F2 as(b2 & u2 & D2 & R2 & T2).
rewrite D1 in D2;injection D2 as <-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as <-;cbn[route_distinct]in Dst;
try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(step_seq_first _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(step_seq_second _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_dec _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_bind _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
Qed.

(* Relative recovery of the system_route call inside process_unchecked_system_transaction. *)
Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(excluded_entry system_route_mark sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque [sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>system_route_mark p &&sys_allowed f &&excludes_site system_route_mark sys_allowed q
|seq_first::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(system_route_mark p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(system_route_mark p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F) q,rel_check ds p=true ->code s=guest_table ->reached p s q w ->system_route_mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route system_route_mark(function_body guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\ route_distinct sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\system_route_mark system_route=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Within one system transaction invocation, the system_route call state is unique. *)
Theorem system_route_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w1 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Qz176d.

Module Qz176e.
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
Import Qz5 Qz3 Qz81 Qz18 Qz1e Qz2ac Qzf7 Qze3 Qz4a6 Qzc5c Qz1050 Qz1c7 Qz1c2 Qz3b8 Qze0 Qz55 Qz4fa Qz56.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz176b Qz176d Qz31b Qz173 Qz1400 Qzcc1.
Local Abbreviation loop_entry:=(Seq tx_loop tx_loop_tail).
Local Example distinct_systems_to_loop:route_distinct systems_to_loop first_system_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem unique_transaction_loop_entry {F}(start u v:state 64 F):
mapped start ->reached Qz1e.entry_call start loop_entry u ->
reached Qz1e.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(systems_before_loop start u M A)as(b & R & P).
destruct(systems_before_loop start v M B)as(c & S & Q).
assert(E:b=c)by(exact(unique_beacon_call_state start b c (proj1 M) R S));subst c.
exact(follows_det _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M R)) distinct_systems_to_loop P Q).
Qed.

Theorem transaction_loop_entry_cut {F}(start en init:state 64 F) lower:
mapped start ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
reached Qz1e.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(reached_transaction_history_path start en M At)as(i & head & j & ls & rv & ret & I & P & _).
rewrite <-(unique_transaction_loop_entry start i init M I R).
exact(N.le_trans _ _ _ T (path_clock_bound _ _ _ _ P)).
Qed.
End Qz176e.

Module Qz176f.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz1e Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615 Qz164a.
Open Scope N_scope.

Definition block_environment_rows {F}(s:state 64 F) bs bo:=
represented_rows s bs (fun items=>forall row,List.In row items ->apart_from(environment_gap bs bo)row).

Theorem decoder_environment_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs ws ->block_environment_rows s bs bo ->block_environment_rows t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(proj2(older_block_rows s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.

Theorem guarded_transaction_environment_rows {F}(start first en:state 64 F) lower bo arr pl rows n bs ws:
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let combined:=fun u=>guard u /\block_environment_rows u bs bo in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->combined init) ->
(forall u v rv,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(reached_transaction_entry_invariant start lower combined _ _ Body en M At Cut Init).
- intros u v E [G Gap];split;[exact(guarded_transaction_frame _ _ _ _ _ _ _ _ u v E G)|].
change(block_environment_rows (state_frame v) bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T [(Mu & [Out Cat] & Word & Receipt) Gap].
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Receipt)as(E & End).
split;[|exact(decoder_environment_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Gap)].
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.

Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz1617 Qz5 Qz3.
Lemma initial_environment_rows {F}(s:state 64 F) bs bo:
sourceBase<=w2n bs ->initial_block_tables s bs ->block_environment_rows s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k (-> & ->) Seg.
pose proof(initial_block_receipt_rows s bs (block_key_address bs) bo Low Init (N.le_refl _) hp items Bind Ready row In x k Seg)as Apart.
unfold segment_apart,receipt_region_size in *;lia.
Qed.




Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.




Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz176f.

Module Qz1770.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition block_decode_site(p:prog 64):=match p with DecCall _ _ f _ (Seq Skip (Seq (Call _ g _) _))=>bool_decide(f=strlit "decode_transaction") && bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry alloc_output_mark block_decode_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_decode_site before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark block_decode_site before_block_output tx_iteration=false /\
forallb(excluded_entry block_decode_site Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site block_decode_site Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry block_decode_site clear_family)(functions guestAst)=true /\excludes_site block_decode_site clear_family clear_output=true /\
block_decode_site output_init=false /\block_decode_site(Seq clear_output output_tail)=false /\block_decode_site tx_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem iteration_record_frontier {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(block_record_at_observer block_decode_site tx_iteration start s lower decoder_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_decode_site start s tx_iteration lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End Qz1770.

Module Qz1771.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import Qz5.
Lemma mapped_call_signature {F}(s:state 64 F) f (vs:list(panSem.v 64)) ps fn sh b ls rt:
code s=guest_table ->FLOOKUP guest_table f=Some(ps,(fn,sh)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->
b=fn /\ls=FEMPTY |++ list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate L].
Qed.
End Qz1771.

Module Qz1772.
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
Import Qzb53 Qz954 Qz18.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,
reached Qz1e.entry_call start trie_row row ->has_word row(strlit "m")h ->typed_root_handle row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(trie_row,row)=(None,t) ->typed_root_handle t h /\indexed_descriptor_values t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached Qz1e.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
evaluate(index_loop,s)=(None,t) ->typed_root_handle t mark).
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
assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start (dec_clock s) trie_row M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key (conj Kr(Order ltac:(lia) key K))) B)as(Tu & Vu).
assert(TreeU:has_word u(strlit "m")mark)by(unfold has_word;rewrite(framed_sound(strlit "m")trie_row eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Hm Initial Arr Count V Loop).
Qed.
End Qz1772.

Module Qz1773.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1448 Qzae1 Qzb9b Qzb5c Qzb1e Qz159 Qzb54 Qzb53 Qz9f7 Qz9b1 Qz8f3 Qz956 Qz955 Qz197 Qz932 Qz389 Qz173 Qz1e Qz81 Qz1011 Qze1 Qze3 Qz31e Qz1010 Qz1 Qz3 Qz5 Qz23 Qz8ad Qz450 Qz5d5 Qz44f Qz18 Qz42 Qz968 Qz282 Qz4f Qz951 Qzb9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz81.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Import Qz1772 Qzb61 Qz927 Qzb5b Qz389.
Definition start_key_before {F}(start:state 64 F)(arr:word 64):=
forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition execution_index_inputs {F}(start entry:state 64 F):=exists mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->start_key_before start arr) /\w2n mark<=w2n heap_limit.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
separated_index_rows start ->
indexed_descriptor_call entry mark arr n ->(0<n ->start_key_before start arr) ->
w2n mark<=w2n heap_limit ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz1e.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz81.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Handle:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark (empty_index_path_graph u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(matched_descriptor_entry entry head mark arr n Call Keys Old)as(Ar & Count & V).
pose proof Call as(_ & _ & _ & Bound & Space & _).
assert(Inv:=separated_index_loop start head caller mark arr n M (declaration_base _ _ _ D) Rows
(reached_trans _ _ _ _ _ _ At Head) Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold has_word;rewrite(framed_sound(strlit "m")index_loop eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End Qz1773.

Module Qz1774.
Import Qz64.
Import Qze1.
Import Qze7.
Import extra.
Import Qz890.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qzc64 Qzc65 Qzc6e Qzc6d Qz37c Qz376 Qz90 ProtectedGlobal Qz2b5 Qz42 Qz18.
Import Qz40 Qz1c2 Qzc Qz10 Qze3.
Import Qz1771 Qz11c Qz1773.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz81.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem indexed_iteration_states {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last /\globals d=globals s.
Proof.
intros C Ix Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & D & Cont & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in *;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in *.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter & Sh & Rt).
assert(Rd:reached tx_iteration s tx_decoder_body d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached tx_iteration s tx_cont c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(sequence_normal _ _ _ _ Cont)as(c0 & Sk & Tail);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(sequence_normal _ _ _ _ Tail)as(mid & RunCall & End).
assert(Site:reached tx_iteration s tx_call c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(ordinary_call_exit _ _ _ _ _ RunCall Logic.I)as(vals & p & binds & sh & ret & last & A & L & Body & _ & ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold has_word in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature c _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Rc) Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tick:clock c<>0)by(exact(returned_discard_has_clock _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:Qz81.entry_call c(strlit "process_transaction")[loc "tx";loc "i"] tx_body ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick))) end.
assert(At:reached tx_iteration s tx_body en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:has_word en(strlit "index")(n2w i))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(sequence_normal _ _ _ _ End)as(tmp & Sk & Inc);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(assignment_state _ _ _ _ Inc)as(advance & _ & ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.

Theorem descriptor_iteration_return_globals {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros C Index Run.
destruct(indexed_iteration_states s t i C Index Run)as(d & z & en & last & val & ret & Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End Qz1774.

Module Qz1775.
Import Qz1.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1770 Qzc5c Qzc56 Qz8b8 Qz71f Qzf Qz31b Qz17c.
Import Qz1c7 Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qz1774.
Definition previous_slot_writes {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,finish) ->reached tx_iteration(dec_clock head)tx_body en ->
has_word en(strlit "index")(n2w(N.of_nat j)) ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem prior_slots_on_loop_prefix {F}(start initial head:state 64 F) j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->previous_slot_writes start lower bo off limit ->
reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached Qz1e.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia) ltac:(lia))as(Bp & Old).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(indexed_iteration_states (dec_clock prior) finish (N.of_nat j) (proj1 Mi) Ix Run)
as(d & dz & en & z & val & rv & DecodeAt & Decode & Min & Reach & Index & Men & Body & Out & _ & Gin).
destruct(iteration_record_frontier start (dec_clock prior) lower bo M B U P Iter ltac:(lia) Bp)
as(hp & fp & sp & Ptr & Ord & Room).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite Gin;exact Ptr).
destruct(decoder_prior_word d dz hp fp sp val (bo+n2w off)%w (path_mapped _ _ _ _ Mi DecodeAt) Pd Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)
as(_ & _ & _ & _ & Input).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia) Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem reached_indexed_slot {F}(start en:state 64 F) lower bo off i:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->previous_slot_writes start lower bo off i ->
reached Qz1e.entry_call start tx_body en ->has_word en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
(FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->
memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(reached_transaction_caller_edge start en M Site)as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch)as(iter & ls & rv & last & At & Inner & Call & Decode & G2 & Mem2 & Dom2 & Iv).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
assert(Branch:reached tx_iteration (dec_clock head) tx_body en)by(eapply reached_child;eassumption).
pose proof(path_clock_bound _ _ _ _ Branch)as Time.
assert(Visit:reached Qz1e.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply reached_trans;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(prefix_ordinal _ _ _ Past (reached_first_ordinal _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:has_word en(strlit "index")(n2w(N.of_nat j)))by(unfold has_word;rewrite Index,Iv;exact Ordinal);unfold has_word in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(prefix_rank _ _ _ Past (proj2(path_mapped _ _ _ _ M Init)))as(_ & Rank).
pose proof(transaction_rank_cap initial)as R;assert(transaction_capacity<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(prior_slots_on_loop_prefix start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh & Eh).
destruct(iteration_record_frontier start (dec_clock head) lower bo M B U P At ltac:(lia) Bh)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(decoder_prior_word (set_locals ls(dec_clock(dec_clock head))) last hp fp sp rv (bo+n2w off)%w Mi Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End Qz1775.

Module Qz1776.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1770 Qz1255 Qz160e.
Import SourceSemantics.


Import Qz1.

Import Qzc5c Qzc56 Qz31b.
Import Qz1c7 Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qz1774.
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qz1e.
Import Qz1770 Qz1255 Qz160e.
Import Qzf Qz6ad Qz17c Qz71f Qzd1c Qz469 Qze3 Qz8b8 Qzccc Qzcca.
Import Qz1775.

Example environment_name_checked:forallb(Qz17c.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

(* a word below the block state survives the transaction decoder into the reached process_transaction entry *)
Theorem transaction_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
exists iter,reached Qz1e.entry_call start tx_iteration iter /\reached tx_iteration iter tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\
forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(reached_transaction_caller_edge start en M At)as(u & U & Edge & Ge & Me & _ & _).
destruct(decoder_before_dispatch_path start u M U)as(iter & ls & rv & last & Iter & IU & Entry & Dec & Gu & Mu & _ & _).
pose proof(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as IE.
pose proof(path_clock_bound _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) IE)).
- intros bo target Bo Small.
destruct(iteration_record_frontier start iter lower bo M B Prior Saved Iter ltac:(lia) Bo)as(hp & fp & sp & Ptr & Ord & Room).
destruct Entry as(vs & Args & Look & Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(decoder_prior_word _ last hp fp sp rv target Md Ptr Ord ltac:(lia) Dec)as(_ & _ & _ & _ & Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.

(* the per-transaction obligation: a returning process_transaction keeps its own block environment word be+32 *)
Definition returning_environment_word {F}(start:state 64 F) lower:=forall en z rv be,
reached Qz1e.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

(* as IterationDecoderOperand.iteration_decoder_preserves_operand, for any cell below the block output record *)
Theorem iteration_decoder_below_output input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start tx_iteration s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->
evaluate(tx_iteration,s)=(None,t) ->source_work statement_steps tx_iteration s=Some work ->
exists entry z rv, reached tx_iteration s tx_body entry /\ evaluate(tx_body,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target /\memory_globals t=memory_globals z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(iteration_record_frontier start s lower bo M B Prior Saved At Time Bo)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(completed_tx_iteration s t work (proj1 Ms) Run Work)as(d & dz & en & z & tx & rv & cost & proc & Decode & _ & _ & Dom & Code & InMem & OutMem & EndMem & Exec & _ & _ & Reach & _).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:arena_pointers d hp fp sp)by(unfold arena_pointers;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(decoder_prior_word d dz hp fp sp tx target Md Pd Ord ltac:(lia) Decode)as(_ & _ & _ & _ & Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.

Lemma earlier_transactions_word input ctxt s0 k initial head j lower bo be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->returning_environment_word start lower ->
reached Qz1e.entry_call start tx_loop initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\
memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(reached_trans _ _ _ _ _ _ Loop (prefix_loop_path _ _ _ Past))as Visit.
destruct(loop_enters_children _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp & Ep & Old).
destruct(source_work_total statement_steps tx_iteration (dec_clock prior))as(w & Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(iteration_decoder_below_output input ctxt s0 k (dec_clock prior) finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia) Bi Small Run Price)as(en & z & rv & Reach & Body & Input & Out).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) Reach));exact Ep. }
pose proof(Frame _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Reach) Body ltac:(lia) Ee)as Keep.
split;[|split].
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")outside_block_callers tx_iteration=true) _ _ Run);exact Bp.
- rewrite(run_keeps_key _ _ environment_name_checked (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")outside_block_callers tx_iteration=true) _ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.

(* the block environment word, kept by every returning transaction, reaches each process_transaction entry *)
Theorem reached_entry_word input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->returning_environment_word start lower ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
exists initial,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail) initial /\
reached (Seq tx_loop tx_loop_tail) initial tx_body en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\
forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(transaction_entry_word input ctxt s0 k en lower D M B U P Site Cut)as(iter & At & Inner & Be & Words).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(initial & j & Init & Past).
pose proof(path_clock_bound _ _ _ _ Inner)as Time.
assert(Visit:reached Qz1e.entry_call start tx_loop initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached (Seq tx_loop tx_loop_tail) initial tx_loop head).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Past)]. }
assert(Whole:reached (Seq tx_loop tx_loop_tail) initial tx_body en).
{ eapply reached_trans;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")outside_block_callers(Seq tx_loop tx_loop_tail)=true) Whole)).
- intros bo be Bs Ee Small.
destruct(earlier_transactions_word input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh & _ & Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End Qz1776.

Module Qz1777.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qz1656 Qzc0c Qz184 Qzc08 Qzc06 Qz670 Qzd4 Qz378 Qz1644 Qz29c Qz175 Qze0 Qzfc Qzd7f Qz8b8 Qz628 Qze3 Qz81 Qz54 Qzf7 Qz5ff Qzfe6.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1c6 Qz164a Qz1615.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import Qz1649 Qz1061.
Import Qz1767 Qz1776 Qz17c Qzfda.
Lemma same_memory_represented_rows {F}(s t:state 64 F)bs prop:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
represented_rows s bs prop ->represented_rows t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom & Read) & Fields);split;[split|exact Fields].
+ now rewrite <-D.
+ unfold gas_cell in *;now rewrite <-Mem.
- intros r I;destruct(Ready r I)as(L & W & S & C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(table_contents_frame t s hp hp _ _ _ (table_lanes r) _ C (N.le_refl _) W eq_refl
(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.

Lemma same_memory_receipt_rows {F}(s t:state 64 F)bs bo arr:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
block_receipt_rows s bs bo arr ->block_receipt_rows t bs bo arr.
Proof.
intros D B Mem R;exact(same_memory_represented_rows s t bs _ D B Mem R).
Qed.
End Qz1777.

Module Qz1778.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qz1620 Qz1769 Qzc08 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628 Qz81.
Import Qz64f Qz55 Qz56 Qz1777 Qz64e Qz629 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the environment gap [key, bo) is the receipt interval with its base lowered to the block key
   buffer: block rows separated from [key, arr+128) are separated from both *)
Lemma environment_rows_from_receipt_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_environment_rows s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_rows_from_base {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold segment_apart,receipt_region_size in *;lia.
Qed.

Lemma receipt_base_from_rows {F}(s:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->block_receipt_rows s bs(block_key_address bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

(* one row frame for a system return, stated for the lowered base, gives both separations *)
Theorem system_rows_from_base_frame {F}(s t:state 64 F) bs bo arr:
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
(block_receipt_rows s bs(block_key_address bs)arr ->block_receipt_rows t bs(block_key_address bs)arr) ->
block_environment_rows s bs bo ->block_receipt_rows s bs bo arr ->
block_environment_rows t bs bo /\block_receipt_rows t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(receipt_base_from_rows s bs bo arr Lo Hi E R))as T.
exact(conj(environment_rows_from_receipt_base t bs bo arr Lo Hi T)(receipt_rows_from_base t bs bo arr Lo Hi T)).
Qed.

(* represented rows only read the state frame *)
Lemma represented_rows_frame {F}(u v:state 64 F) bs property:
state_frame v=state_frame u ->represented_rows u bs property ->represented_rows v bs property.
Proof. intros E R;change(represented_rows(state_frame v)bs property);rewrite E;exact R. Qed.

(* incorporation: any frame-invariant state property crosses incorporate_tx_into_block given its two
   call-level steps, the builder incorporation call and the merge body *)



(* the row residuals for incorporation, at the lowered base *)
Definition rows_at_base {F}(s:state 64 F) bs arr:=block_receipt_rows s bs(block_key_address bs)arr.




(* a read-only callee keeps the rows *)



Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.




Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].



(* the residual for one body: every writer callee reached from it keeps the lowered-base rows *)






(* the merge step (M) of incorporation_rows_at_base, from its writer callees *)



(* the builder step (B), through the update_builder_from_tx call *)
End Qz1778.

Module Qz1779.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma block_record_offsets spec:List.In spec(block_rows++[account_index_table]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.

(* block rows bound at the same slots in two states have the same table addresses *)
Lemma aligned_rows {F}(s t:state 64 F) bs specs xs items:
(forall spec,List.In spec specs ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
List.Forall2(represents_block_row t bs)specs xs ->List.Forall2(represents_block_row s bs)specs items ->
forall q,List.In q xs ->exists i,List.In i items /\table_address i=table_address q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_ & Gx) & _);destruct Ri as((_ & Gi) & _).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j & Ij & E);exists j;split;[right;exact Ij|exact E].
Qed.

(* one htab_set on a grouped table keeps the lowered-base block-row separation, when every group
   member avoids the lowered-base interval and the block record is an owned region *)






(* htab_union_into: only htab_item (read-only) and htab_set *)



(* the merge writer obligation, reduced to the htab_set calls reached from the merge entry (directly
   or inside htab_union_into), htab_new and htab_get *)
End Qz1779.

Module Qz177a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma reusable_group_with_gap {F}(s:state 64 F) hp owns(G:word 64->N->Prop) rows:
reusable_instance_group s hp(fun b n=>owns b n \/G b n)rows <->reusable_instance_group s hp owns rows /\(forall r,List.In r rows ->apart_from G r).
Proof.
split.
- intros(Items & Pairs);split;[split;[|exact Pairs]|].
+ intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+ intros r In b n c k Gb S;exact(proj2(Items r In) b n c k(or_intror Gb)S).
- intros((Items & Pairs) & Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.

(* the reusable-group insert keeps any region its members avoid, when the region lies below hp *)
Theorem reusable_insert_keeps_gap {F}(s t:state 64 F)hp owns(G:word 64->N->Prop) r rows key value ret:
instance_ready s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->apart_from G q) ->
(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\instance_ready t stop(replace_arrays r new) /\
reusable_instance_group t stop owns(replace_arrays r new::rows) /\(forall q,List.In q(replace_arrays r new::rows) ->apart_from G q) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':reusable_instance_group s hp owns'(r::rows))by exact(proj2(reusable_group_with_gap s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns' rows b n /\contained_word b n cell).
{ intros cell Q;destruct(Query cell Q)as(b & n & Os & C);exists b,n;split;[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(insert_block_row_with_reusable_peers s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)
as(stop & new & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t stop owns G _)Grp2)as(G1 & G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

(* a whole htab_union_into into dst keeps a region all members avoid (block_union_returns over owns plus the region) *)
Theorem union_keeps_gap {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop) dst rows src rv:
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_htab_union_into)start ->
has_word start(strlit "src")(table_address src) ->has_word start(strlit "dst")(table_address dst) ->
List.In src rows ->table_bytes src=table_bytes dst ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->
reusable_instance_group start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->apart_from G q) ->
evaluate(function_body guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
exists h a,heap_ptr_at t h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
(replace_arrays dst a=dst \/w2n hp<=w2n(array_keys a)) /\instance_ready t h(replace_arrays dst a) /\
reusable_instance_group t h owns(replace_arrays dst a::rows) /\(forall q,List.In q(replace_arrays dst a::rows) ->apart_from G q) /\
forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(block_union_returns initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready
(proj2(reusable_group_with_gap start hp owns G _)(conj Grp Gap)) Run)
as(h & a & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(reusable_group_with_gap t h owns G _)Grp2)as(G1 & G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

(* the lowered-base rows from a reusable group containing the block rows, all avoiding the interval *)
Theorem rows_from_reusable_group {F}(s0 t:state 64 F) stop owns bs arr items members:
let G:=fun(b:word 64)(n:N)=>b=block_key_address bs /\n=receipt_region_size(block_key_address bs)arr in
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s0 bs(record_offset spec)) ->
List.Forall2(represents_block_row s0 bs)(block_rows++[account_index_table])items ->
(forall i,List.In i items ->exists m,List.In m members /\table_address m=table_address i) ->
reusable_instance_group t stop owns members ->(forall q,List.In q members ->apart_from G q) ->
rows_at_base t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(aligned_rows s0 t bs _ xs items Same BindT Bind0 q Inq)as(i & Ii & Ai).
destruct(Cover i Ii)as(m & Im & Am).
assert(Eq:q=m).
{ apply(reusable_address_unique t hp' stop q m(fresh_instance_is_reusable t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.

Import Qz4f5 Qz1777 Qz1778.



(* htab_get is an arithmetic reader (htab_find_leaf's Break included), so it keeps the rows *)



(* merge_writer_rows with the htab_get case discharged *)
End Qz177a.

Module Qz177b.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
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
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Definition merge_gap(bs arr:word 64)(b:word 64)(n:N):Prop:=b=block_key_address bs /\ n=receipt_region_size(block_key_address bs)arr.
Definition ts_keepers f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qz17c.entry_ok(strlit "ts")ts_keepers)(functions guestAst)=true /\
keeps_key(strlit "ts")ts_keepers union_body=true /\keeps_key(strlit "bs")after_init_name union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_record_offsets spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.

(* the merge prefix state: block rows (insertion-ready) and other grouped tables, all apart from the
   lowered interval, with the block and transaction records owned *)
Definition top_state {F}(s:state 64 F) hp owns bs ts arr old others:=
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
(forall spec,List.In spec tx_rows ->exists q,List.In q others /\represents_block_row s ts spec q) /\
(forall r,List.In r old ->instance_ready s hp r) /\
reusable_instance_group s hp owns(old++others) /\List.NoDup(map table_address(old++others)) /\
(forall q,List.In q(old++others) ->apart_from(merge_gap bs arr)q) /\
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
88<=w2n(block_key_address bs) /\w2n(block_key_address bs)+24<=w2n arr+128 /\w2n arr+128<=w2n hp /\
owns bs 80 /\owns ts 72.

Definition same_shape(x y:table_instance):=Qzc08.table_address x=Qzc08.table_address y /\table_bytes x=table_bytes y /\Qzc08.table_stride x=Qzc08.table_stride y.
Lemma shape_rows {F}(s t:state 64 F) base specs xs ys:
(forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w /\
gas_cell t base(record_offset spec)=gas_cell s base(record_offset spec)) ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2 same_shape xs ys ->List.Forall2(represents_block_row t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D & G);destruct Rx as((Dx & Gx) & Bx & Sx);destruct Sh as(A & B & C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite <-B;exact Bx|rewrite <-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma same_shape_refl l:List.Forall2 same_shape l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.

Theorem top_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached Qz1e.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached Qz1e.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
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
exists h,old';split;[lia|].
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

Definition five_unions:=[seq_second;seq_second;seq_second;seq_second;seq_second].

Lemma union_entry {F}(initial s u:state 64 F) off tail(r:prog 64):
reached Qz1e.entry_call initial(Seq(direct_union off)tail)s ->child_run(Seq(direct_union off)tail)s r u ->
r=tail ->tail<>direct_union off ->reached Qz1e.entry_call initial(direct_union off)s /\evaluate(direct_union off,s)=(None,u).
Proof.
intros At E -> Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

(* the five top-level unions of merge_tx_into_block keep top_state *)
Theorem top_unions {F}(initial x y:state 64 F) hp owns bs ts arr old others:
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
exists h old',w2n hp<=w2n h /\top_state y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(top_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(top_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(top_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(top_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(top_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
exists h5,o5;split;[lia|exact T5].
Qed.

Import Qz64f Qz6e3 Qz1c6 Qz40 Qz64e Qz54 Qzf0.
(* the storage loop of merge_tx_into_block, after the five unions *)
Definition dec_body(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=dec_body(dec_body(dec_body(dec_body after_direct_unions))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition storage_exit:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0) end.
Example storage_shapes:
(exists k e q,after_direct_unions=Dec k One e q /\(exists k2 e2 q2,q=Dec k2 One e2 q2 /\(exists k3 e3 q3,q2=Dec k3 One e3 q3 /\
(exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\
storage_seq=Seq storage_loop storage_exit /\storage_loop=While storage_guard storage_body /\
storage_exit=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.

(* a state-frame property preserved by every reached iteration body holds from after_direct_unions to
   the merge return *)
Theorem storage_loop_frame {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
normal_frame root start P storage_body ->P(state_frame y) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->P(state_frame z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1 & e1 & q1 & S1 & k2 & e2 & q2 & S2 & k3 & e3 & q3 & S3 & k4 & e4 & S4) & Sq & Sl & Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & _ & _ & R1 & E1 & ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & _ & _ & R2 & E2 & ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))
by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(normal_frame_loop root start P storage_guard storage_body Body)as LoopFrame;rewrite <-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(state_frame u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Import Qz682 Qz4ff.
(* the storage-loop invariant: top_state, and every value stored in the block storage outer table
   (bs+32) and in the transaction storage outer table (ts+32) is the address of a grouped table *)
Definition member_value(others:list table_instance)(v:word 64):=exists q,List.In q others /\Qzc08.table_address q=v.
Definition storage_inv {F} owns bs ts arr(s:state 64 F):=exists h old others,top_state s h owns bs ts arr old others /\
(exists bouter,gas_cell s bs 32=panSem.Word bouter /\outer_values s bouter(member_value others)) /\
(exists outer,gas_cell s ts 32=panSem.Word outer /\outer_values s outer(member_value others)).

(* the loop predicate: some state with the same frame satisfies the invariant (the table predicates
   are not invariant under clock and locals by conversion) *)
Definition storage_frame_inv {F} owns bs ts arr(s:state 64 F):=exists x,state_frame x=state_frame s /\storage_inv owns bs ts arr x.

Lemma top_state_rows {F}(s:state 64 F) h owns bs ts arr old others:
top_state s h owns bs ts arr old others ->rows_at_base s bs arr.
Proof.
intros(_ & _ & _ & _ & _ & Bind & _ & _ & Grp & _ & Gap & _).
apply(rows_from_reusable_group s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.

(* merge_tx_into_block keeps the lowered-base rows: the five unions, then the storage loop under the
   explicit outer-value seed and the per-iteration obligation *)
Theorem merge_rows {F}(initial x y z:state 64 F) hp owns bs ts arr old others ret:
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
(forall h old' others',top_state y h owns bs ts arr old' others' ->
(exists bouter,gas_cell y bs 32=panSem.Word bouter /\outer_values y bouter(member_value others')) /\
(exists outer,gas_cell y ts 32=panSem.Word outer /\outer_values y outer(member_value others'))) ->
normal_frame(function_body guestFn_merge_tx_into_block)x(storage_frame_inv owns bs ts arr)storage_body ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(top_unions initial x y hp owns bs ts arr old others M At Route T0)as(h & old' & _ & Ty).
assert(Iy:storage_frame_inv owns bs ts arr(state_frame y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(storage_loop_frame _ x y z _ ret(path_code _ _ (proj1 M) _ _ At)(route_reaches _ _ _ _ _ Route)Iter Iy Run)as(w & Fw & h' & o & ot & Tw & _).
apply(represented_rows_frame w z bs _ (eq_sym Fw)).
exact(top_state_rows w h' owns bs ts arr o ot Tw).
Qed.
End Qz177b.

Module Qz177c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qze99 Qz1144 Qz15be Qze97 Qzc08 Qz15c2 Qz107e.
Import Qz16af Qz16ac Qz1136 Qz15c3.
Lemma registered_scan_tables_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
state_frame t=state_frame s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz177c.

Module Qz177d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz15b2 Qz15b6 Qz15b7 Qz1189 Qz1094.
Import Qz15b8 Qz15b9 Qz140e.
Theorem scan_vector_word_frame {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
runtime_tables_owning u bs tx msg fence first owns ->runtime_catalog_apart_from_packet u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ scan_table_descriptor_words u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell /\w2n cell+8<=floor) \/account_header_field u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(growing_vector_input_word start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low & End)|Header];[exact(packet_catalog_at_earlier_word u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(packet_catalog_for_account_header u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold gas_cell;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold gas_cell;apply Keep;right;right;exists aw,off;auto.
Qed.
End Qz177d.

Module Qz177e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Definition account_scan_remaining_calls:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=listed_builder_call account_scan_remaining_calls f || listed_builder_call(map fst account_vector_targets) f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>listed_builder_call scan_readers f ||account_scan_writer f)account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz177e.

Module Qz177f.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz15bf Qz15bc.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
(runtime_tables_owning s bs tx msg fence first owns /\
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s h parts records zones msg
else catalog_protected_region parts records zones packet bytes)).

Theorem registered_interval_by_mode (warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Extra & IX) H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a [L U];pose proof(catalog_read_piece_floor s hp dir parts records zones floor (proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b k Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End);apply Keep;lia. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S [L U];pose proof(instance_span s hp index b k Ready S).
destruct Ready as(Base & W & Wide & Live);pose proof(table_contents_segments s hp _ _ _ _ Live Base Wide b k S)as(_ & _ & End);apply Keep;lia. }
assert(ExtraT:(if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg
else catalog_protected_region parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet & Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.





Theorem registered_heap_owned_interval {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply (registered_interval_by_mode false). Qed.
End Qz177f.
