From Candidate Require Import ProofBatch0073 ProofBatch0069 ProofBatch0068 ProofBatch0055 ProofBatch0053 ProofBatch0046 ProofBatch0033 ProofBatch0001 ProofBatch0039 ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0051 ProofBatch0067 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0006 ProofBatch0023 ProofBatch0028 ProofBatch0074 ProofBatch0075 ProofBatch0059 ProofBatch0021 ProofBatch0018 ProofBatch0038 ProofBatch0066 ProofBatch0054 ProofBatch0024 ProofBatch0050 ProofBatch0029 ProofBatch0037 ProofBatch0072 ProofBatch0060 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0076 ProofBatch0035 ProofBatch0052 ProofBatch0064 ProofBatch0020 ProofBatch0041 ProofBatch0058 ProofBatch0116 ProofBatch0094 ProofBatch0095 ProofBatch0070 ProofBatch0032 ProofBatch0045 ProofBatch0014 ProofBatch0047 ProofBatch0036 ProofBatch0056 ProofBatch0078 ProofBatch0004 ProofBatch0042 ProofBatch0010 ProofBatch0048 ProofBatch0005 ProofBatch0057 ProofBatch0090 ProofBatch0061 ProofBatch0009 ProofBatch0087 ProofBatch0080 ProofBatch0086 ProofBatch0007 ProofBatch0025 ProofBatch0063 ProofBatch0084 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0034 ProofBatch0043 ProofBatch0105 ProofBatch0065 ProofBatch0077 ProofBatch0081 ProofBatch0089 ProofBatch0083 ProofBatch0082 ProofBatch0088 ProofBatch0062 ProofBatch0017 ProofBatch0019 ProofBatch0091 ProofBatch0071 ProofBatch0079 ProofBatch0085 ProofBatch0092 ProofBatch0115 ProofBatch0101.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2d00.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz2f4 Qz1569 Qz184b Qz14f7 Qz19b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz996 Qz1565 Qz1820 Qz1878 Qz173f Qz173e.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Lemma ordinary_request_same_headers {F}(s t:state 64 F)bs pl rows n bo arr cells c:
transaction_request_invariant bo arr pl rows n bs cells s ->transaction_request_invariant bo arr pl rows n bs cells t ->
cells c ->admission_header_words s t pl bo.
Proof.
intros ((h & sk & block & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _) & Cats)
((h' & sk' & block' & tab' & _ & _ & _ & _ & (_ & _ & _ & Fields') & _) & Cats') I.
destruct(Cats c I)as((_ & _ & _ & _ & _ & H48 & H56) & _).
destruct(Cats' c I)as((_ & _ & _ & _ & _ & H48' & H56') & _).
split;intros off E;cbn[List.In]in E;destruct E as[<-|[<-|[]]].
- exact(eq_trans H48'(eq_sym H48)).
- exact(eq_trans H56'(eq_sym H56)).
- exact(eq_trans(proj2(proj2(Fields' 56 arr(or_introl eq_refl))))(eq_sym(proj2(proj2(Fields 56 arr(or_introl eq_refl)))))).
- exact(eq_trans(proj2(proj2(Fields' 64 (n2w 0)(or_intror(or_introl eq_refl)))))(eq_sym(proj2(proj2(Fields 64 (n2w 0)(or_intror(or_introl eq_refl))))))).
Qed.

Import Qzb38.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2d00.

Module Qz2d01.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz2f4 Qz1569 Qz184b Qz14f7 Qz19b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz996 Qz1565 Qz1820 Qz1878 Qz173f Qz173e.
Import Qz1598 Qz1597 Qzd24 Qz40a Qzd5c Qzced Qz6b7 Qzd57 Qz13e5 Qzd54 Qz183 Qz156d.
Theorem ordinary_catalog_from_environment_cells {F}(pre e:state 64 F) p bs pl rows n bo arr tx log buf c dir floor:
mapped pre ->reached tx_body pre p e ->installed_key_address e ->
request_output_state pre bo arr(n2w 0) ->prior_withdrawal_catalog pre bo arr pl rows n bs c ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c.
Proof.
intros M Path (owner & Owner & Key) Out (Payload & (idx & Journal) & Ix & h0 & d0 & parts & records & zones & buf0 & floor0 &
_ & _ & _ & _ & _ & KeyEnd & _) J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0 & PlLow & PlHigh & RowsLow & RowsHigh & P48 & P56).
pose proof Group as(h & os & fs & Hp & _ & Limit & _ & TxFit & Bs & _);rewrite Bs in Owner;injection Owner as <-.
destruct Journal as(hp & sk & actual & block & old & _ & K0 & J0 & Cap0 & Low & Before & End & Gap & _ & Bl).
rewrite J in J0;injection J0 as <-.
destruct Bl as(Bb & _ & Sponge & _ & _ & Sep & _);rewrite B0 in Bb;injection Bb as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & SkClosed & _).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)
by(exact(proj2(reached_keeps_key _ _ SkClosed _ _ _ _ (proj1 M)(eq_refl:keeps_key sk_key after_init_name tx_body=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as <-.
destruct journal_globals_fixed as((_ & Jclosed) & (_ & Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))
by(rewrite(proj2(reached_keeps_key _ _ Jclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite(proj2(reached_keeps_key _ _ Cclosed _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "journal_cap")after_init_name tx_body=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))
by(change(FLOOKUP(globals e)builder_key=Some(ValWord buf));rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ (proj1 M)(eq_refl:keeps_key builder_key after_builder_name tx_body=true)Path));exact Buf).
destruct Out as(_hp & _sk & _block & _tab & _ & _ & _ & _ & (Bo & BoFit & _ & Fields) & _).
assert(Fe:output_fields e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M)(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj (ltac:(lia):w2n arr+128<=w2n h) Limit))|]].
intros off v I;destruct(Fields off v I)as(Small & Dom & Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto]. }
destruct(active_group_journal_read_layout e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab & R).
assert(JournalE:journal_output_state e bo arr(n2w 0)).
{ exists h,(block_key_address bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(journal_output_forget _ _ _ _ JournalE)|].
unshelve refine(scan_recovers_prior_withdrawal_catalog e bs pl rows n bo arr tx log buf c dir floor Group Scan _ (ex_intro _ _ JournalE)
Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj (eq_trans(PlCells 48 (or_introl eq_refl)) P48)
(eq_trans(PlCells 56 (or_intror(or_introl eq_refl))) P56))))))).
Qed.
End Qz2d01.

Module Qz2d02.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qzd95 Qz2c8 Qz248 Qz630.
Import Qz1740 Qz1820 Qz751 Qz17dc.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End EnvironmentStage.
End Qz2d02.

Module Qz2d03.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
Import Qz17e7 Qz17f7.
Import Qz184a Qz1443 Qz14f4 Qz6b1.
Import Qz185d Qz1597.
Theorem catalog_table_header_floor {F}(s:state 64 F)bs pl rows n bo arr c:
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_header_floor s bs (w2n bs+80).
Proof.
intros(_ & _ & (hp & log & buf & items & idx & _ & _ & _ & _ & _ & _ & Repr & Gr & _) & _) row tab I Slot.
destruct(find_represented_catalog_row s bs _ _ row Repr I)as(item & Member & (_ & Eq) & _).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base & _) & Apart).
assert(Sep:segment_apart(n2w 88)(w2n bs+80-88)(table_address item)88).
{ apply Apart;[unfold buffer_block_regions,withdrawal_block_regions;do 5 right;auto|left;auto]. }
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End Qz2d03.

Module Qz2d04.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qz14f7 Qz6b5 Qz189b Qz19a9 Qz2d03 Qz185d Qz184f Qz17e0 Qz1444 Qz9fd Qzc2d Qzc30 Qzd60 Qz1433 Qz9c4 Qz173e Qz1822 Qz67b Qz162 Qz7e Qz4b Qz436.
Open Scope N_scope.

Theorem warming_block_rows {F}(e site:state 64 F)bs pl rows n bo arr ws prop:
prior_withdrawal_catalog e bo arr pl rows n bs ws ->w2n sponge_frontier<=w2n bs ->
warming_state_frame e site ->
(forall h a,heap_ptr_at e h ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
represented_rows e bs prop ->represented_rows site bs prop.
Proof.
intros Cat Low ((hp & top & He & Ht & Cap) & Reach & Dom & Byte & Globals) Words Sep.
pose proof(catalog_table_header_floor e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(represents_block_row site bs)(block_rows++[account_index_table])items).
{ refine(ProofBatch0074.Qz17e0.append_block_slots e site bs hp items ltac:(lia) Dom _ Bind).
intros a [Lo Hi];apply(Words hp a He);lia. }
assert(G:instance_group site hp(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame e site hp hp _ items Group (N.le_refl _) Dom Byte).
intros item b len a I Seg [Left Right].
pose proof(instance_span e hp item b len (proj1(proj1 Group item I)) Seg)as Span.
pose proof(bound_row_header e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(bound_instance_list_unique site last hp bs _ xs items Slots Bt Ready (fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind (fun q I=>proj1(proj1 Group q I))).
Qed.
End Qz2d04.

Module Qz2d05.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1851 Qzd6a Qz1822 Qz1823 Qzd77 Qzd6b Qz67b Qz9fd Qzd63 Qz889 Qzc30 Qzd62 Qzd68 Qzd64 Qz162 Qzc2d Qz14f0 Qzde7 Qzd60 Qz46 Qz6b5 Qz4b Qz6b0.
Open Scope N_scope.

Import Qz1736 Qz1444 Qz9ec Qz19a4 Qz9f7 Qz680 Qz1852.
Import List.
Import ListNotations.

Definition environment_table_interval {F}(s:state 64 F)bs arr:=
forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
receipt_separated_items(block_key_address bs)arr(old++fresh).

Theorem layout_environment_interval {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)) ->
reg bo(receipt_region_size bo arr) ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
environment_table_interval s bs arr.
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) Gap Rec Lo Hi
tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as <-.
destruct(record_groups_agree s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_ & _ & St & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold segment_apart,receipt_region_size in *;lia.
Qed.

Theorem warmed_interval_from_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
forall msg first,warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\cold_message_rows site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first
(top & warm & Top & Al & Lim & Room & Before & End & Rows & Pair & Distinct & Low).
exact(own_warmed_interval_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap
Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.

Definition environment_protects_interval {F}(e:state 64 F)bs pl rows n bo arr base:=
forall tx log buf,active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh).

Lemma lowered_interval_protected {F}(e:state 64 F)bs pl rows n bo arr:
environment_table_interval e bs arr ->environment_protects_interval e bs pl rows n bo arr(block_key_address bs).
Proof.
intros Gap tx log buf (h & old & fresh & H & _ & _ & _ & _ & _ & Name & _) hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End Qz2d05.

Module Qz2d06.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz17e8 Qz17dc Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before mark_msg process_message_binding(transaction_after_fresh false)=Some msg_node /\
first_before environment_mark mark_msg(transaction_after_fresh false)=Some environment_allocation.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz186a Qz184e Qz17e7 Qz752 Qz186b.
Import Qz188e Qzb06 Qz2f5 Qz14f7.
Import Qz1852 Qz189a.
Import Qz189b Qz1899 Qzdc9 Qzdb Qz46.
Import Parameters.

Definition creation_count_source {F}(e:state 64 F) lower:=
forall a,caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).

Theorem warmed_creation_environment {F}(e site:state 64 F) msg first fence:
heap_ptr_at e fence ->warmed_message_tables site msg fence first ->
warmed_recipient site msg(environment_recipient_value e) ->gas_cell site msg 24=Word(n2w 0) ->
warming_origin e site msg ->
(forall a,caller_path mark_msg msg_node a environment_allocation e ->clock site<=clock a ->
(forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\
(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0)) ->
(forall a u,caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a msg ->
(forall h,heap_ptr_at e h ->w2n h<=w2n msg) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->
creation_lookup_word u (clock site)(fence+n2w 152)%w) ->
empty_message site msg fence.
Proof.
intros Hp (top & warm & _ & _ & High & _ & Fit & End & _)
(key & K & _ & _ & Value) Zero
(a & Path & Visit & M & Ha & Limit & Order & Header & Older & _) Count Read.
rewrite Zero in K;injection K as <-.
destruct(Count a Path (path_clock_bound _ _ _ _ Visit) Value)
as(te & Hte & Floor & Named & Below & Z).
unfold heap_ptr_at in Hte,Hp;rewrite Hp in Hte;injection Hte as <-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8 (Word fence) ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(warm_binding_message_fields a sn s1 msg tab M Ha Limit At Edge Htab) fence Named).
- unfold gas_cell in *;apply eq_trans with (memory a (fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite frame_slot_offset|rewrite frame_slot_offset|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];
change(dimword 64)with 18446744073709551616 in *;change scratchStart with 2952790016 in *;lia.
Qed.
End Qz2d06.

Module Qz2d07.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1851 Qzd6a Qz1822 Qz1823 Qzd77 Qzd6b Qz67b Qz9fd Qzd63 Qz889 Qzc30 Qzd62 Qzd68 Qzd64 Qz162 Qzc2d Qz14f0 Qzde7 Qzd60 Qz46 Qz6b5 Qz4b Qz6b0.
Open Scope N_scope.

Import Qz1852.

Theorem own_warmed_regions_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm (extra:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,heap_ptr_at e hp ->
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall r,List.In r(old++fresh) ->apart_from extra r) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n fence) ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:instance_group site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size [Reg|Ex] Seg;[exact(proj2(proj1 Old item I) b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(join_warmed_groups site h first top extended(old++fresh) warm
Protected ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,extended;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.
End Qz2d07.

Module Qz2d08.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1851 Qzd6a Qz1822 Qz1823 Qzd77 Qzd6b Qz67b Qz9fd Qzd63 Qz889 Qzc30 Qzd62 Qzd68 Qzd64 Qz162 Qzc2d Qz14f0 Qzde7 Qzd60 Qz46 Qz6b5 Qz4b Qz6b0.
Open Scope N_scope.

Import Qz1736 Qz1852 Qz2d07.

Theorem warmed_admission_regions {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->
message_tables_owning site bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len)
/\cold_message_rows site bs tx fence.
Proof.
intros (Group & Bounds & Sep) Fence D B Bs Ts Keep
(top & warm & Top & Al & Max & Start & Msg & Fit & Bind & Warm & Unique & Low).
exact(own_warmed_regions_with_rows e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep
Fence Top Al Max (Bounds fence Fence) Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.

Import Qz189b Qz1899 Qz1853 Qz188e Qz1 Qzb38 Qzdb Qz46 Qz67e.

Theorem warmed_admission_sender {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra e ->heap_ptr_at e fence ->
has_word e(strlit "sender")sender ->owned_query 20 extra sender ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
warmed_message_tables site msg fence first ->warming_origin e site msg ->
let regions:=fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in
gas_cell site msg 16=Word sender /\owned_query 20 regions sender /\message_tables_owning site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender (Fit & Cover) D B Bs Ts Keep Tables
(a & Path & _ & M & Ha & Limit & _ & Header & _) regions.
split.
- refine(warmed_sender_word a site msg sender M Ha Limit _ Header).
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(warmed_admission_regions e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End Qz2d08.

Module Qz2d09.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* returning_transaction_catalog_after_fresh_with_journal without the current transaction's return:
   only the fresh call and a clock floor after it are needed. *)
Theorem fresh_transaction_catalog_with_journal {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(transaction_with_catalog system)s ->
evaluate(Qz996.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
End Qz2d09.

Module Qz2d0a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f Qz2d09.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

(* ordinary_fresh_invariant without the current transaction's return. *)
Theorem ordinary_fresh_invariant_reach {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body s ->evaluate(Qz996.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->transaction_request_invariant bo arr pl rows n bs cells s ->
transaction_request_invariant bo arr pl rows n bs cells mid /\ordinary_fresh_tables bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0 & H0)Low(Out & Cat).
assert(At2:reached Qz1d.entry_call start(Seq Qz996.fresh_tx_call(transaction_after_fresh false))s)by exact At.
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & Klo & Before & End & _) & _).
assert(Bo:88<=w2n bo)by lia.
pose proof(fresh_transaction_request_output start s mid lower bo arr (n2w 0) M B Site U P
ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(fresh_transaction_catalog_with_journal start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))
as(tx & log0 & buf & dir & floor & _ & _ & _ & Fl & Buf & Al & Tx & Group & Scan & _).
exists tx,log0,buf,dir,floor;auto 8.
Qed.

(* ordinary_transaction_environment_named without the current transaction's return. *)
Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
has_word e(strlit "sender")key /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site
Tail Cut BoP Jp ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Code Fit Q Sender Order (conj L(conj Cs(conj Sl Rt))))
as((Le & Ce & Ee) & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12 (split;[assumption|]).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(admission_header_words_trans pre m e pl bo (ordinary_request_same_headers pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(admission_header_words_trans m p e pl bo).
- exact(ordinary_admission_cells input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia) Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & entryLog & Before & EndLog & Names).
destruct(Names _ _ (reached_root _ _))as(_ & _ & Named).
destruct(output_storage_key_binding input ctxt s0 k out _ p D Ro Site)as(owner & Owner & Key).
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & BsP & _) & _).
rewrite BsP in Owner;injection Owner as <-;rewrite Key in Named;injection Named as <-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia) Arr).
Qed.
End Qz2d0a.

Module Qz2d0b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz1819 Qz2c87.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation layout:=(ordinary_mark_layout bs pl rows count bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma sender_scratch_frame (s t:state 64 F) key:
layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
sender_read_before_edit s tx key ->sender_read_before_edit t tx key.
Proof.
intros ((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(w2n_lt hp);lia]).
refine(sender_read_carry s t tx key ltac:(rewrite Gl;reflexivity) Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b & len & Owner & Lo & End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(_ & Away).
specialize(Away addr 64 b len (active_key_region bs pl rows count bo arr tx log builder) Seg).
unfold segment_apart in Away;lia.
Qed.
Theorem code_lookup_sender (s t:state 64 F) key rv:
mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->sender_read_before_edit s tx key ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->sender_read_before_edit t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- refine(sender_read_carry s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(ordinary_key_scratch_layout s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(sender_scratch_frame s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(code_mark_sender bs pl rows count bo arr tx log buf extra u mid key (path_mapped _ _ _ _ M At)
Lu Own Bound K Mark Q Su)as Sm.
refine(sender_read_carry mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
End Qz2d0b.

Module Qz2d0c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1882 Qz1881 Qz1880 Qz2d0b Qz156a Qzdf9 Qz147d Qzced.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem marked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\sender_read_before_edit u tx key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(sender_read_before_edit(state_frame v)tx key);rewrite Fr;exact W]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).
destruct(output_storage_key_binding input ctxt s0 k out (function_body guestFn_get_code) en D Out Inner)as(block & Name & Key).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & _) & Ext & _).
rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out (function_body guestFn_get_code) en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(code_lookup_sender bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key
ltac:(lia) ltac:(lia) Q W Exec).
left;split;[apply active_key_region|lia].
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp & old & fresh & Ptr & A & Lim & BsEnd & TxEnd & Bs & Ts & Blk & Tr & Unique & Gr & Range) & Ext & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(sender_read_carry en z tx key ltac:(rewrite Ts,Tz;reflexivity) Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(sender_cells_peer bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)
Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b & len & Owner & Lo & Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q & I & Bytes & Seg)]];try lia.
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & EndB).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).
refine(sender_read_carry en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
End Qz2d0c.

Module Qz2d0d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz1882 Qz1881 Qz1880 Qz2f5 Qz1c8 Qzde5 Qzcfa Qz1577 Qz994 Qz993 Qz9ff Qz3 Qz17fc Qz187c.
Theorem sender_after_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->sender_read_before_edit en tx key ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->sender_read_before_edit last tx key.
Proof.
intros D start At Nib NB SB Extra U P ((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) & Ext & Apart) Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(sender_read_carry en last tx key _ Dom Byte _ S).
- exact(run_keeps_key (strlit "ts") ws_member (proj1 witness_ts_check) (after_block_read,en) Code (proj2 witness_ts_check) _ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra en key tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x Cell hp old fresh Ptr Block Tx Gr)
as(b & len & Owner & Lo & End).
apply(witness_word_kept en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x /\w2n sponge_frontier<=w2n x /\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q & I & _ & Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span en hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit
(proj2(proj2 Range)) Nib (proj1 Range)(proj1(proj2 Range)) U P Run Cut).
Qed.
Import Qz187d Qz2a0 Qz7 Qzaea Qz890 Qz99a Qz1a2 Qz681.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem optional_sender_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor
(extra:word 64->N->Prop) nib key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
query_owned extra key ->has_word s(strlit "addr")key ->(sender_read_before_edit s tx key \/exists h,aligned 3 key /\w2n h<=w2n key /\sender_empty_rows s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _) & _).
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
assert(Su:sender_read_before_edit u tx key).
{ destruct Initial as[Marked|(h & Al & Low & Rows)].
- exact(sender_read_repeat s u tx key Ms A Marked Mark).
- exact(first_mark_before_edit s u tx key h Ms A Al (proj1 Q) Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu & Cu & _).
assert(Au:has_word u(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached optional s (after_account_mark optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark Ms)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(sender_read_before_edit(state_frame t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
assert(Sm:sender_read_before_edit m tx key)by(change(sender_read_before_edit(state_frame m)tx key);rewrite Frame;exact Su).
assert(Lm:ordinary_mark_layout bs pl rows n bo arr tx log buf extra m)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(sender_read_repeat m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz & Cz & _).
assert(Az:has_word z(strlit "addr")key)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ key v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Same;exact Sz.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
assert(Le:ordinary_mark_layout bs pl rows n bo arr tx log buf extra en)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:sender_read_before_edit en tx key)by(change(sender_read_before_edit(state_frame en)tx key);rewrite Entry;exact Sz).
pose proof(sender_after_block_mark bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf & _).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr tx log buf extra before)
by(change(ordinary_mark_layout bs pl rows n bo arr tx log buf extra(state_frame before));rewrite Exit;exact Lf).
assert(Sb:sender_read_before_edit before tx key)by(change(sender_read_before_edit(state_frame before)tx key);rewrite Exit;exact Sf).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(sender_read_before_edit(state_frame t)tx key);rewrite Final,Last.
refine(sender_after_account_witness input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v
D (reached_trans _ _ _ _ _ _ At Visit) _ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Visit));exact Nib.
Qed.
End Qz2d0d.

Module Qz2d0e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz17fc Qz1557 Qzae9 Qzc2c Qzde9 Qz1471 Qz437 Qz3 Qza12 Qz2a0 Qz29d Qz60.
Local Abbreviation account := (function_body guestFn_get_account).
Import Qz2d0d Qz1882 Qz1881 Qz1880 Qz187d.
Theorem account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
(sender_read_before_edit s tx addr \/exists h,aligned 3 addr /\w2n h<=w2n addr /\sender_empty_rows s tx h) ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(optional_sender_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
change(sender_read_before_edit(state_frame t)tx addr);rewrite Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Sz].
assert(E:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
refine(sender_read_carry b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(sender_cells_peer bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay
ltac:(pose proof(w2n_lt hp);lia) Q R O View x CellX hp old fresh Ptr Block Tx Gr)
as(base & len & Owner & Lo & EndX).
destruct Owner as[(-> & ->)|[Ereg|(q & I & _ & Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(instance_span b hp q base len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia.
Qed.
Theorem first_account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr h rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
aligned 3 addr ->w2n h<=w2n addr ->sender_empty_rows s tx h ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_read_before_edit t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(account_marked_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
Qed.
End Qz2d0e.

Module Qz2d0f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Definition checked_account_tail := match first_sender_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example account_binding_shape:first_sender_account_site=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example account_prefix:
prefix_target(binding_name "acct")[strlit "sender"]check=Some first_sender_account_site /\
arithmetic_prefix(binding_name "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz187d Qz1880 Qz2d0e.
Theorem admission_sender_marked_tail input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qzdf8.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qz2d0f.

Module Qz2d10.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz188a Qz2cf2 Qz2cf7 Qz2cf9 Qz1873 Qz220b.
Import Qz2cf5 Qz2cfa Qz2cfc Qz1830 Qzd2f.
Import Qz2d0c Qz2d0f Qz1880 Qz187d.
Theorem price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\
has_word bound(strlit "sender")key /\sender_read_before_edit bound tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->
storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz188a.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz188a.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_marked_tail input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P (reached_trans _ _ _ _ _ _ Out Here) Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce)
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm).
pose proof Empty as(_ & Htx & _).
destruct(marked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Sm)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(sender_read_before_edit(state_frame z)tx key);rewrite Final;exact Sz|].
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
Qed.
End Qz2d10.

Module Qz2d11.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Qz188d Qz188c Qz1873 Qz161.
Import Qz2cf3 Qz2cf5 Qz2cf6 Qz1830.
Import Qz2d0e Qz1881 Qz1880.
Theorem second_account_marked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
sender_read_before_edit p tx key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\sender_read_before_edit bound tx key /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
destruct ProofBatch0076.Qz188d.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & _).
assert(MarkEn:sender_read_before_edit en tx key).
{ change(sender_read_before_edit s tx key);refine(sender_read_carry p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name (or_introl MarkEn) Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qz2d11.

Module Qz2d12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Import Qz1883 Qz958 Qz67f.
Import Qz1819 Qzd57.
Import Qz1884.
Import Qz1885.
Lemma sender_phase_high {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n bs<=w2n x ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz2d12.

Module Qz2d13.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Import Qz1883 Qz958 Qz67f.
Lemma overlay_value_outside_search {F}(s:state 64 F) hp item ks ns key (extra:word 64->N->Prop):
instance_ready s hp item ->table_bytes item=20 ->table_stride item=24 ->apart_from extra item ->
query_owned extra key ->singleton_sender_view s (table_address item)ks(n2w 24)ns(n2w 1)key ->
~singleton_sender_cells(table_address item)ks(n2w 24)ns(n2w 1)key(node_field_word ns(n2w 1)(n2w 8)).
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape) Size Str Apart [Fit Query] V.
set(a:=table_arrays_at item)in *;set(cap:=array_capacity a)in *.
assert(Ix:1<=cap)by(unfold cap,array_capacity;lia).
assert(L:exists pos,insertion_table_layout s (table_address item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
set(ns:=array_nodes a)in *.
assert(At8:w2n(node_field_word ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(bounded_node_field ns(n2w 1)(n2w 8) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off & Off & Header)|[Tag|(j & J & [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,frame_slot_offset in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(bounded_node_field ns(n2w 1)(n2w 24) cap ltac:(pose proof(w2n_lt(array_order a));lia) Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(row_query_segment(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia) Ix
ltac:(pose proof(w2n_lt ns);lia))as(_ & Words).
assert(Q:query_words (array_keys a+n2w 1*n2w 24)%w 20 (node_field_word ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold sender_leaf_key;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:query_words key 20(node_field_word ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b & len & R & Low & High).
assert(Seg:instance_segments item ns ((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold segment_apart in Apart;lia.
Qed.
Theorem repeat_overlay_set {F}(s t:state 64 F) bs pl rows count bo arr tx log buf extra tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
sender_overlay_present s tx key ->gas_cell s tx 16=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros Group ((Ts & r & rk & rn & Read & View & Lane) & o & ok & onode & Over & Ov) Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
pose proof Group as((hp & old & fresh & Ptr & A & Limit & BsFit & TxFit & Bs & Ts' & Block & Tx & Unique & Gr & Range) & Ext & Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ fresh row Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(gas_cell s tx 16=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item (old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~singleton_sender_cells tab ok (n2w 24) onode (n2w 1) key(node_field_word onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(overlay_value_outside_search s hp item ok onode key extra
(proj1(proj1 Gr item I)) Size Str (Apart hp old fresh Ptr Block Tx Gr item I) Q Ov). }
destruct(overlay_set_keeps_read bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run
r rk rn Read View)as(Keep & Header).
set(accept:=fun (base idx:word 64)=>base=onode /\idx=n2w 1).
destruct(resident_sender_set_exact s t tab key (Word value) ret accept M T K V
(singleton_view_index s tab ok (n2w 24) onode (n2w 1) key accept Ov (conj eq_refl eq_refl)) Run)
as(G & base & idx & (-> & ->) & Value & Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(singleton_view_frame s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End Qz2d13.

Module Qz2d14.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz19d Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.
Import Qz1883 Qz2d13 Qz1884 Qz1881 Qz1882 Qz1880 Qz1819.
Theorem journal_set_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit & Cover).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=sender_regions(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply allocated_sender_query;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,transaction_peer_cell bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(sender_peer_extent bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia) Above x Geo);apply Write;assumption. }
change(sender_overlay_present(state_frame t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(first_overlay_set bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
refine(sender_read_carry s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(sender_cells_peer bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Ticket R O Vw x X).
- refine(repeat_overlay_set en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se
(path_mapped _ _ _ _ M At) Te Ke Ve Q Body).
exact(sender_present_transport bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia) Ticket G Dom Byte PeerKeep Present).
Qed.
End Qz2d14.

Module Qz2d15.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.
Import Qz2ced Qz2cee Qzde3 Qz684 Qz2a0 Qz993 Qz889 Qz19d Qz8c.
Import extra.
Import Qz2d14 Qz1883 Qz1880.
Theorem ordinary_write_sender_present {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->
(sender_read_before_edit s tx key \/sender_overlay_present s tx key) ->query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->
sender_overlay_present t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
exact(journal_set_sender_present en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End Qz2d15.

Module Qz2d16.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz183 Qz50 Qz4b Qz436 Qzd6c Qz1158 Qzea6 Qz9fd.
Open Scope N_scope.
Import Qz12e3 Qzd78 Qze1d Qzdb Qz1.
Import Qzdea Qze58 Qz12e5 Qze55 Qz9f7 Qz67b Qz46.
Import Qz12f4 Qz12f3.
Import Qz1f92 Qz12ec.
Import Qz6b0 Qz1f93 Qzc30 Qz6b5 Qz6af Qzd6a Qz162.
Import alignment.
Import Qz5 Qz3 Qz1f94 Qzf81 Qzf80 Qzf13 Qz17 Qzded Qz46 Qz1 Qz67b Qz2f5 Qz9ae Qzc6c Qz9f7 Qz562.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz889 Qzd63 Qzd64 Qzd65 Qzd66 Qzefa Qz66e Qzd82 Qzc2d Qzc30.
Import Qz993 Qz1f97.
Import Qz63 Qzde4 Qzde3 Qzde2 Qz464 Qz60 Qza12 Qzd70 Qz7 Qz2a0 Qz7f Qz17e.
Import Qz1fb9.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,state_frame t=state_frame s ->Pre s ->Pre t.
Hypothesis Data:data_stable P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:state_frame t=state_frame s ->P s ->P t.
Proof. intros E;apply(Data s t (f_equal (@memory _ _)E)(f_equal (@globals _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). Qed.
Local Lemma first_call s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(direct_return_frame _ _ _ _ End))(First en u (Var Local(strlit "addr"))(Var Local(strlit "a")) val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem first_commit_post s t val ret:mapped s ->Pre s ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(first_call s u val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
lazymatch goal with |- P ?fin=>apply(frame last fin eq_refl) end;apply(frame z last(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0090.Qz1fb9.destroy_returns P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End Qz2d16.

Module Qz2d17.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd62.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qz14a5 Qz1444 Qz9fd Qzc2d Qzc30 Qz9f7 Qz13e7 Qz6af.
Import Qz154e Qz18a5 Qz151c Qz14f2 Qz14e9 Qz14f0 Qz14be Qz14d5 Qz151b Qz17.
Import Parameters.

Import Qz1736 Qz17fc.
Import Ast.
Import Qz2cec Qzddf Qz1562 Qz3 Qz154e Qz50 Qz5 Qz7e Qz1 Qz9b7 Qz9ec Qz6b0 Qz2ff.
Import Qz2ced Qz2cee Qzde3 Qz684 Qz2a0 Qz993 Qz889 Qz19d Qz8c.
Import extra.
Import Qz2cef Qz186c Qz1fb9 Qzd70 Qz161 Qzde2 Qz51.
Import Qzddd Qzde4 Qz63 Qz2a0 Qz131 Qza12.
Import Qz2cf0 Qz2d15 Qz2d16 Qz1884 Qz1883 Qz1880 Qz1819 Qz1881.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv := (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage (F:=F)).
Local Abbreviation status s := (sender_read_before_edit s tx key \/sender_overlay_present s tx key).
Theorem sender_commit_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u /\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\
inv v /\sender_overlay_present v tx key).
assert(PreFrame:forall u v,state_frame v=state_frame u ->Pre u ->Pre v).
{ intros u v Frame [I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(state_frame v));rewrite Frame;exact S. }
assert(Data:data_stable Post).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u /\sender_overlay_present u tx key).
{ intros u (v & Mv & D & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,root_known_empty,gas_cell;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _) & Ext & _).
refine(sender_present_transport bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia) _
ltac:(rewrite Gl;reflexivity) Dom Byte _ W).
- apply allocated_sender_query;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu ((Lu & Cu & J & Cap & Sl & Rt) & S) A V Write.
pose proof(ordinary_write_sender_present u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
exists v;split;[exact(mapped_preserved _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,root_known_empty;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(first_commit_post Pre Post key PreFrame Data _ _ Write s t val ret M (conj Inv Status) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I & Present).
exact(Write u v e1 e2 value Mu (conj I(or_intror Present)) A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Align & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);exact(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Theorem sender_commit_tail_present (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(state_frame en));rewrite Entry;exact Status).
pose proof(sender_commit_present en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv) StatE A V Body)as Present.
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
change(sender_overlay_present(state_frame t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End Qz2d17.

Module Qz2d18.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz21f6 Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz1873 Qz188c Qz2cea.
Import Qz1867 Qz2d0e Qz1883 Qz1885.
Theorem sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
regions key 24 ->aligned 3 key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
sender_phase live mid tx key /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(PhaseZ:sender_phase live z tx key).
{ destruct live.
- pose proof Layout as((hp & os & fs & Ptr & A & Hi & _) & _).
destruct(account_overlay_frame en z value key hp (fun _=>True) (path_mapped _ _ _ _ Ms Enter) Name Ptr A Hi
(present_sender_pair en tx key (fun _=>True) Phase) Get)as(_ & Words & _).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
apply(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey
ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence) Dom Byte
(fun x Top=>Words x Logic.I Top) Phase).
- exact(account_marked_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name (or_introl Phase) Get ltac:(lia)). }
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qzdf8.reached_byte_order _ _ _ _ At);symmetry;exact(Qzdf8.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ exact(sender_phase_older b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey
ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity) Dm Be Old PhaseZ).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz2d18.

Module Qz2d19.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz21f6 Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz1873 Qz188c Qz2cea.
Import Qz2ceb Qz2cf0 Qz220b Qzd57 Qz147d Qz161.
Import Qz2d17 Qz1885 Qz1883 Qz1880 Qz2d18.
Theorem returning_edit_sender_present input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->sender_phase live s tx key ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_overlay_present t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(sender_mutation_phase input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & PhaseM & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:sender_read_before_edit mid tx key \/sender_overlay_present mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(sender_commit_tail_present bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Own AlignKey KeyLow Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) Status A V Commit)as Present.
change(sender_overlay_present(state_frame t)tx key);rewrite Exit;exact Present.
Qed.
End Qz2d19.

Module Qz2d1a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz188c Qz2cea.
Import Qz2ceb Qz2cf0 Qz220b Qzd57 Qz147d Qz161.
Import Qz2cf1 Qz188d Qz1843 Qz10a4 Qz101c Qz93e Qz1873 Qz1888 Qz21f6.
Import Qz2cf2 Qzde4 Qz1885 Qz2d12 Qz2d19 Qz1883 Qz1880.
Definition balance_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition balance_site:=Seq(withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip environment_allocation).
Local Abbreviation cut := (before_mark balance_mark second_account_tail).
Local Definition allowed f := bool_decide(f=strlit "increment_nonce") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Example balance_cut:first_before balance_mark environment_mark second_account_tail=Some balance_site /\
spine_slot balance_mark (strlit "sender") second_account_tail=true /\
checked_frame_control fee_primitive allowed cut=true /\(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true /\
allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem before_balance_marked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path balance_mark balance_site e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
inv e /\exists live,sender_phase live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,sender_phase live v tx key).
assert(Own:regions key 24)by(right;auto).
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|destruct Wu as(live & Phase);exists live;change(sender_phase live(state_frame v)tx key);rewrite Fr;exact Phase]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins balance_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2(proj2 balance_cut)))) At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live & Phase);exists true.
refine(returning_edit_sender_present input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) _ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty
Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+ apply bool_decide_spec in N;exact(Edit N).
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split.
2:{ destruct Wu as(live & W);exists live.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
pose proof Lz as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
exact(sender_phase_high en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)
ltac:(rewrite Ts,Tz;reflexivity) Dom Byte High W). }
exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split.
2:{ destruct Wu as(live & W);exists live;pose proof L as((hp & os & fs & Hp & _) & _).
refine(sender_phase_older en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey
ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity) Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1(proj2(proj2 balance_cut))) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init(ex_intro _ false StartW)))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
End Qz2d1a.

Module Qz2d1b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a.
Import Qz109a Qzddd Qz21f7 Qz146f Qzde9.
Import Qz188c Qz2cea.
Import Qz2ceb Qz2cf0 Qz220b Qzd57 Qz147d Qz161.
Import Qz2cf1 Qz188d Qz1843 Qz10a4 Qz101c Qz93e Qz1873 Qz1888 Qz21f6.
Import Qz2cf2 Qzde4 Qz1885 Qz2d12 Qz2d19 Qz1883 Qz1880.
Import Qz2d1a Qz684 Qz8c Qz9b4.
Local Abbreviation balance_call := (withdraw_call(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma balance_call_exit {F}(s e:state 64 F):
caller_path environment_mark environment_allocation e balance_site s ->
exists z,evaluate(balance_call,s)=(None,z) /\state_frame z=state_frame e /\clock z=clock e.
Proof.
intros Path;destruct(before_mark_frame _ _ _ _ _ Path)as(z & Run & Fr).
destruct(before_mark_clock _ _ _ _ _ Path)as(z' & Run' & E);rewrite Run in Run';injection Run' as <-.
change(evaluate(Seq balance_call (Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_call,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;
cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exists last;auto.
Qed.
Theorem environment_sender_present input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
aligned 3 key ->w2n tx<=w2n key ->inv s ->sender_read_before_edit s tx key ->
sender_overlay_present e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(split_caller_path balance_mark environment_mark _ _ _ _ _ Path (proj1 balance_cut))as(u & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(before_balance_marked input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage
D U P Out Price Site Head ltac:(lia) Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)
as((L & Scan & Empty) & live & Phase).
destruct(balance_call_exit u e Tail)as(z & Call & Frame & Cl).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & fin & Args & Look & Body & _ & Exit).
assert(Entry:Qz7e.entry_call u (strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")] pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:has_word u(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head (proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key (proj1 Mu) eq_refl Su Entry)as(-> & Name).
set(en:=set_locals ls(dec_clock u))in *.
assert(Esite:reached admission_binding price (sender_edit_body true) en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Visit);lia) Bo)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(returning_edit_sender_present input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions
D U P Out Price Esite Bo (proj1(Names _ _ Esite)) ltac:(intros entry nib AtNib Nib NB b len [[_ Hi]|[-> ->]];lia)
SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty (or_intror(conj eq_refl eq_refl)) AlignKey KeyLo Phase Body Cf)as Present.
change(sender_overlay_present(state_frame e)tx key);rewrite <-Frame,Exit;exact Present.
Qed.
End Qz2d1b.

Module Qz2d1c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2d00 Qz2d01.

Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f Qz2d09.
Import Qz2d0a.
Open Scope N_scope.

(* The environment-level request invariant without the current transaction's return. *)
Theorem ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e /\
(digit_workspace_before start pl ->input_nibble_order start pl ->admission_header_words pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _ & Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.

Theorem ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists tx log buf dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\
aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
w2n bs+80<=w2n key /\query_owned regions key /\ w2n tx+72<=w2n storage /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & J & B & Al & Buf & Fit & Fl & Order & Q & Size & L & Scan & Empty & _).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.

Theorem ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off [48;56] ->gas_cell e pl off=gas_cell pre pl off) ->
(forall off,List.In off [56;64] ->gas_cell e bo off=gas_cell pre bo off) ->
transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(ordinary_transaction_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P
Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(FromPre:reached tx_body pre (transaction_after_fresh false)m)
by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre (cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
pose proof(output_storage_key_binding input ctxt s0 k out environment_allocation e D Ro (reached_trans _ _ _ _ _ _ Site (cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output & Prior).
assert(Each:forall c,cells c ->request_output_state e bo arr(n2w 0) /\prior_withdrawal_catalog e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx & log & buf & dir & floor & key & storage & J & B & Al & Lo & Hi & Fl & _ & _ & _ & L & Scan & _).
exact(ordinary_catalog_from_environment_cells pre e environment_allocation bs pl rows n bo arr tx log buf c dir floor
(path_mapped _ _ _ _ M Root) AtE Sk Output (Prior c InC) J B Al Lo Hi Fl (proj1 L) Scan PlCells BoCells). }
destruct Cells as(c & C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.

Theorem ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
digit_workspace_before start pl ->input_nibble_order start pl ->transaction_request_invariant bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c & InC).
destruct(ordinary_transaction_environment_observed_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)
as(tx & log & buf & dir & floor & key & storage & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Words).
destruct(Words Digit Nib)as(Pl & Bo).
exact(ordinary_environment_invariant_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End Qz2d1c.

Module Qz2d1d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.
Import Qz2d0a Qz2d09.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* transaction_sender_before_nonce without the current transaction's return. *)
Theorem transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->
(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
transaction_request_invariant bo arr pl rows n bs cells pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
forall c,cells c ->exists out p q tx log buf dir floor key,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached Qz1d.entry_call start output_init out /\reached output_init out admission_binding p /\
reached admission_binding p second_account_tail q /\caller_path environment_mark environment_allocation e second_account_tail q /\
aligned 3 key /\w2n tx+72<=w2n key /\has_word q(strlit "sender")key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions q /\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor /\
sender_read_before_edit q tx key /\sender_overlay_present e tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions e /\w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(second_account_marked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Mb)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5 (split;[assumption|]);split;[lia|];do 4 (split;[assumption|]).
split;[exact(environment_sender_present input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq)) Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order (conj Lq(conj Cq Eq)))).
Qed.
End Qz2d1d.

Module Qz2d1e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz189b Qz1817 Qz1551 Qzde7 Qzd6a Qzd62 Qz154e Qz14f7 Qz436 Qz162 Qz630 Qz1d Qz7e Qz19b Qz3a5 Qz249 Qz1a3 Qz5f Qz31c Qz60f Qz13e7 Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.
Import Qz13e5 Qz1e1f.
Import Qz751 Qz1853 Qz189a Qz4b.
Import Qz18ad Qz1822 Qzd77 Qzd6b.
Import Qzdc9 Qzdb.
Import Qz1fe9.
Import Qz1fea Qz1852.
Open Scope N_scope.


(* warmed_wrapper_catalog without the wrapper entry: the warm message tables give the site heap pointer and its alignment. *)
Theorem warmed_wrapper_catalog_reach {F}(e site:state 64 F) bo arr pl rows n bs ws
tx log buf dir floor fence(msg first:word 64):
mapped e ->warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->
heap_ptr_at e fence ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
warmed_message_tables site msg fence first ->
active_block_transaction_tables site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me ((eh & top & He & Ht & Span) & ToSite & Dom & Byte & Globals)
Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as <-.
destruct WT as(h & warm & Ptr & Al & _).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as <-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)
by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k [<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In decoder_catalog_globals];tauto. }
split.
- exact(active_table_frame e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl))) Dom Byte Keep).
- apply(bounded_catalog_above_block e site bs pl rows n bo arr tx log buf ws dir floor eh h (w2n eh) Me Group
(withdrawal_catalog_before_seed e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))
Bs ltac:(lia) He Ht Al Span Dom Byte Keep Names).
Qed.
End Qz2d1e.

Module Qz2d1f.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz17e8 Qz17dc Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Import Qz186a Qz184e Qz17e7 Qz752 Qz186b.
Import Qz188e Qzb06 Qz2f5 Qz14f7.
Import Qz1852 Qz189a.
Import Qz1899 Qzdb.
Import Qz189b Qz1e48 Qz1ad2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The ordinary environment warming at an invoke site, also exporting both access-row links of the site's message. *)
Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells (watch:state 64 F->word 64->Prop):
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
(forall e h,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e ->heap_ptr_at e h ->forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(transaction_after_fresh false)mid ->lower<=clock site ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
(exists c,cells c) ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->
(forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->inv e /\block_header_floor e bs (w2n sponge_frontier)) ->
(forall e a mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->lower<=clock a ->heap_ptr_at a mv ->
w2n mv<=w2n heap_limit ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->warming_key_count a /\warming_row_inputs a) ->
(forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
heap_ptr_at a mv ->(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\sender_protected_pair u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->sender_protected_pair u key (fun y=>y=x)) ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\
((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid /\lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e & ToE & EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(path_clock_bound _ _ _ _ Ras)as Ta;pose proof(path_clock_bound _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie & Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(environment_anchor_geometry start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)
as(mv & Ha & Limit & Ia & Sp & Lay & Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(ordinary_prefix_arenas start mid lower M B U P Mid ltac:(pose proof(path_clock_bound _ _ _ _ Rma);lia))
as(h & fp & sp & [H _] & Lo & Hi & _).
destruct(Warm e a mv ToE ltac:(lia) EtoA ToA ltac:(lia) Ha Limit Order)as((k & Nk & Bound) & Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(alloc_bounds_at_anchor mid a h mv (n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)
Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite NkVal;lia))as(KS & KK).
destruct(transaction_environment_heap start e environment_allocation M B eq_refl AtE)as(eh & He & _ & Le & _).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n mv)
by(intros x W;pose proof(WordRange e eh ToE ltac:(lia) Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\warmed_message_tables site mv mv first /\
(forall valid,(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->seeded_recipient s1 mv valid) ->warmed_recipient site mv valid) /\warming_header_transfer a site mv /\warming_word_transfer a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site (watch e) WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists sponge_state_address,sponge_pad_address;exact Lay) KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA & TX);split;[|exact(conj KA TX)].
destruct(precompile_warming_region start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _ (reached_root _ _)Cr))
as(base & Pb & L & R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia) EtoA ToA Ha Order R Sender Keep)as(key & Name & Pair & Words).
split;[exact(creation_call_from_sender_pair a u mv bo arr pl rows n bs cells (clock site)key Ha Ia Name Pair)|].
intros x W;exact(resident_lookup_word u key (clock site)x (path_mapped _ _ _ _ Ma R) Name (Words x W)).
- exact After. }
destruct Fr as((first & Links & Named & Tables & Target & Header & Older) & Fr & Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(environment_message_frozen_frame start e a eh bo arr pl rows n bs cells sponge_state_address sponge_pad_address
M AtE EtoA He Le Cells Ie);[|exact(initialized_environment_sponge start e M B AtE)].
intros d x D Read;exact(prefix_catalog_read_floor e eh bs pl rows n bo arr d _ He (proj2 Ie d D) Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold has_word in Named,Hm0;rewrite Named in Hm0;injection Hm0 as <-;exact Links|].
split;[exact(frozen_inv bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras) Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(frozen_core_at bo arr pl rows n bs cells e eh a Ma (reached_byte_order _ _ _ _ Rea) Fa)as(_ & _ & _ & _ & K1).
destruct(frozen_core_at bo arr pl rows n bs cells a mv site Ms (reached_byte_order _ _ _ _ Ras) Fr)as(_ & _ & (top & Ht & Low & High) & _ & K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key [->|In].
+ exact(proj2(reached_keeps_key _ _ (proj1 message_transaction_pointer) _ _ _ _ (proj1 Me)
(proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+ rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top & warm & Ptr & Al & Lim & Room & Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older (warmed_funding_split start a site mv (proj1 M) Ma Ha Limit AtA Header)))))))))].
apply (Target (environment_recipient_value e));intros sn s1 tab Q Edge Tab.
exact(proj2(warming_target_from_environment start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia) Ie He x W)as(Floor & BoundX);exact(environment_message_word e a eh _ _ x Me He Le
(initialized_environment_sponge start e M B AtE) EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c & C).
apply(frozen_receipt_rows a site mv bs pl rows n bo arr c cells Ma (path_mapped _ _ _ _ Ma Ras)
(reached_byte_order _ _ _ _ Ras) Ha C (proj2 Ia c C));[|exact Fr].
apply(frozen_receipt_rows e a eh bs pl rows n bo arr c cells Me Ma (reached_byte_order _ _ _ _ Rea) He C
(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End Qz2d1f.

Module Qz2d20.
Import Qz18ad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e1f Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2d00 Qz2d01.
Import Qz2d02 Qz1740 Qz173f Qz1991 Qz1837 Qzd5e Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qz2d03.
Import Qz189a.
Import Qz1823 Qz1852 Qz1fea Qz13e5 Qzd57.
Import Qz2d04 Qz184f Qz2d05.
Import Qz2d06 Qzdc9.
Import Qz2d08 Qz1fe9 Qzf0b.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qz46 Qz183 Qz9b7 Qz39b.

Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz996 Qz1a2 Qz9ff Qz60 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.

Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qz2d0a Qz2d09.
Import Qz189b Qz1817 Qz1551 Qzde7 Qzd6a Qzd62 Qz154e Qz14f7 Qz436 Qz162 Qz630 Qz1d Qz7e Qz19b Qz3a5 Qz249 Qz1a3 Qz5f Qz31c Qz60f Qz13e7 Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.
Import Qz13e5 Qz1e1f.
Import Qz751 Qz1853 Qz189a Qz4b.
Import Qz18ad Qz1822 Qzd77 Qzd6b.
Import Qzdc9 Qzdb.
Import Qz1fe9.
Import Qz1fea Qz1852.
Import Qz2d1c Qz2d1d Qz2d1e.
Import Qz2d1f Qz1ad2.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)
Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz1d.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->warmed_catalog_range start site bo arr pl rows n bs c protected).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz1d.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) LocalSite));exact J.
+ split.
* rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ PreCode
(eq_refl:keeps_key builder_key after_builder_name tx_body=true) LocalSite));exact B.
* split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof(warmed_wrapper_catalog_reach e site bo arr pl rows n bs d tx log buf dir floor fence msg first_table
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor WarmTables)as(SiteGroup & Bounded).
pose proof(warmed_wrapper_scan_seed e site bs pl rows n bo arr tx log buf d dir floor fence
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid) Env) Data Older Group Scan Fence SB ltac:(lia) Floor)as Registration.
assert(SenderRegion:message_sender_region site bs tx msg fence first_table).
{ pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).
exists key;eexists;exact(conj SenderCell(conj Query(seed_owned_runtime_tables site bs tx msg fence first_table _ Owned))). }
pose proof Origin as(a0 & _ & _ & _ & _ & _ & _ & _ & _ & gas & bank & available & RegWord & BankWord & Free & Sum & Cap).
pose proof(warmed_input_recipient e site msg bs Value InBlock)as Range.
assert(EmptyEnv:gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence).
{ intro Zero;apply(warmed_creation_environment e site msg first_table fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0 & Name0 & Pair).
exact(resident_lookup_word u key0 (clock site)_ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA)) Vis) Name0 (Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ first_table(conj Named(conj WarmTables(conj (ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0 & os & fs & Hp0 & _ & _ & BT & TxEnd & _).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as <-.
pose proof Data as(_ & _ & Dom & Byte & Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(warmed_empty_storage e site bs pl rows n bo arr tx log (BuilderKeyBuffer buf) h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=warmed_interval_from_rows e site bs pl rows n bo arr tx log buf h0 protected Group
(GapE tx log buf Group) Hp0 LoProtected HiProtected ltac:(lia) Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In decoder_catalog_globals];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qz2d20.

Module Qz2d21.
Import Qz18ad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e1f Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz2f4 Qz1569 Qz184b Qz19b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz996 Qz1565 Qz1820 Qz1878.
Import Qz2d00 Qz2d01 Qz156a Qzced.
Import Qz2d02 Qz1740 Qz173f Qz3a5 Qz249 Qz1991 Qz1837 Qzd5e Qzce6 Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qzb38 Qz2d03.
Import Qz189a.
Import Qz1823 Qz1852 Qz1fea Qz13e5 Qzd57.
Import Qz2d04 Qz184f Qz2d05.
Import Qz2d06 Qzdc9.
Import Qz2d08 Qz1fe9 Qzf0b.
Import Qz173e Qz14f7 Qzd5c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Under the guarded request invariant at a transaction entry, the journal global at any later
   invoke_message site of that transaction ends below the output block and the array. *)
Lemma guarded_journal_bound {F}(en site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
reached tx_body en invoke_message site ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr.
Proof.
intros C(_ & All)Cc R Js.
destruct(All c Cc)as(_ & (idx & hp & key & j & owner & tab & _ & _ & Log & _ & _ & _ & End & Gap & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) R))in Js.
rewrite Log in Js;injection Js as <-.
exact(conj End Gap).
Qed.

(* The same, with the site given by the transaction's fresh call and caller path (as in the guarded warming framework). *)
Lemma guarded_journal_bound_at {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:
code en=guest_table ->transaction_request_invariant bo arr pl rows n bs cells en ->cells c ->
evaluate(Qz996.fresh_tx_call,en)=(None,mid) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n log+journal_bytes<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached tx_body en invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(guarded_journal_bound en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E & G);lia.
Qed.
End Qz2d21.

Module Qz2d22.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Local Abbreviation check := (function_body guestFn_check_transaction).

Theorem returning_check_regions input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out check s ->
evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->has_word s(strlit "sender")key ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(ordinary_admission_account_regions input ctxt s0 k s t lower key rv D U P (reached_trans _ _ _ _ _ _ Out Site) Run Cut Sender)
as(next & last & Visit & Rest & Exit & Name & Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia) High Q L C)as(Ln & Cn & First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out
(reached_trans _ _ _ _ _ _ Site Visit) Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt & Ct & Words).
split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End Qz2d22.

Module Qz2d23.
Import Qz162.
Import Qz1de4.
Import Qzc39 Qz1de0.
Import Qz1de3.
Import Qz159.
Import Qz4da.
Import alignment.
Import Qzd87 Qz4bf Qz4be.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1dde Qz1de2 Qz1dd3 Qz65.
Import Qzd87 Qz1de3 Qz1de1 Qz50 Qz9af.
Local Opaque evaluate guest_table guestAst function_body.
Local Definition tag_write:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition check_top:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem slices_transaction_tag {F}(s b:state 64 F) tx tag:
code s=guest_table ->caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
has_word b(strlit "tx")tx ->has_word b(strlit "t")tag ->gas_cell b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(caller_follows_spine _ _ _ _ _ Path)as P.
change(follows_route [seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second] after_tx_alloc s slices_binding b)in P.
do 7 (let q:=fresh "q" in let u:=fresh "u" in destruct P as(q & u & [= <-] & _ & P)).
change(follows_route [seq_second;seq_second](Seq tag_write(Seq check_top slices_binding)) u5 slices_binding b)in P.
destruct P as(q & after_store & [= <-] & StoreEdge & q' & v & [= <-] & GuardEdge & _ & ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(tag_write,?before)=(None,?post),B:evaluate(check_top,?post)=(None,b) |- _=>
rename A into Put;rename B into Check end.
pose proof(fallthrough_raise_guard _ _ _ _ _ Check)as B.
subst b.
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
unfold has_word in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(stored_word _ after_store _ (loc "t") _ tag (increment_eval _ _ tx (n2w 0) Tx) Tag Put)as(_ & Cell & _).
exact Cell.
Qed.
End Qz2d23.

Module Qz2d24.
Import Qz2ff.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz4b8.
Import Qzb2 Qz71 Qz2c8 Qz29a Qz29c Qz70 Qzca Qz3e.
Import alignment.
Import Qzc8f Qz1dde Qz1ddf Qz10d2 Qz321 Qz4be Qz4bf Qz17dc.
Import Qz1de1 Qz1de4 Qz2c8 Qzd87.
Local Abbreviation choice:=(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Local Opaque evaluate guest_table guestAst.
Local Example choice_scoped:prefix_target recipient_mark [strlit "t"; strlit "tx"]after_slices=Some choice.
Proof. reflexivity. Qed.
Local Lemma tag_before_choice {F}:@record_prefix_frame 8 F(before_mark recipient_mark after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name recipient_mark rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply ProofBatch0086.Qz1de1.prefix_read;reflexivity|
apply ProofBatch0086.Qz1de1.prefix_store;split;vm_compute;discriminate ||reflexivity|
apply ProofBatch0086.Qz1de1.prefix_seq;[reflexivity| |]|apply ProofBatch0086.Qz1de1.prefix_if|
apply ProofBatch0086.Qz1de1.prefix_decl;[discriminate|]|
apply ProofBatch0086.Qz1de1.prefix_framed_call;[lia|first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]]|
apply ProofBatch0086.Qz1de1.prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.
Theorem tag_at_recipient_choice {F}(en b:state 64 F) tx hp fp sp:
mapped en ->has_word en(strlit "tx")tx ->aligned 3 tx ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
caller_path recipient_mark choice b after_slices en ->
gas_cell b tx 0=gas_cell en tx 0 /\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(before_mark_state _ _ _ _ _ Route)as(z & E & Data).
destruct(tag_before_choice en z tx hp fp sp M P O T A Fit E)as(_ & Words).
unfold gas_cell;rewrite <-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- exact(checked_path_slots _ _ _ _ _ _ Route choice_scoped _ (or_introl eq_refl)).
Qed.
End Qz2d24.

Module Qz2d25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Import Qz1dd2.
Import Qz1dd3 Qz3b5 Qz39a Qz248 Qz2c8 Qz1ddd Qz195 Qz2a0 Qz19b Qz1c8.
Import Qz1dde.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Lemma setcode_recipient_value {F}(s t:state 64 F) tx arr j count lo hi (tab:word 64):
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "arr")arr ->has_word s(strlit "k")(n2w j) ->
has_word s(strlit "t")(n2w 4) ->bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(decode_recipient_choice,s)=(None,t) ->
has_word t(strlit "tx")tx /\exists key,has_word t(strlit "w")key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower (loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold decode_recipient_choice in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(read_recipient_arm true,s)=(None,t))in Run.
destruct(width_call_result _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
split;[apply bind_other;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),fixed_bytes_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(address_from_descriptor_table en z arr count lo hi j tab val M ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Rows J End Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
Qed.
End Qz2d25.

Module Qz2d26.
Import Qz5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Import Qz1dd2.
Import Qz1dd3 Qz3b5 Qz39a Qz248 Qz2c8 Qz1ddd Qz195 Qz2a0 Qz19b Qz1c8.
Import Qz1dde Qz1de1 Qzc8f Qz399 Qz2ff Qz321 Qz4b8 Qz3a5 Qz39b Qz1b0.
Import alignment.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Import Qz2d25 Qz70.
Local Example returns_tx:returns_local(strlit "tx")recipient_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_recipient_tag {F}(s t:state 64 F):
evaluate(decode_recipient_choice,s)=(None,t) ->exists tag,has_word s(strlit "t")tag.
Proof.
unfold decode_recipient_choice;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower (loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem typed_recipient_choice_returns {F}(b fin:state 64 F) ret tx arr j count lo hi (tab hp fp sp:word 64):
mapped b ->evaluate(Seq decode_recipient_choice(Seq write_recipient recipient_suffix),b)=(Some(panSem.Return ret),fin) ->
has_word b(strlit "tx")tx ->has_word b(strlit "arr")arr ->has_word b(strlit "k")(n2w j) ->
bounded_descriptors b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
arena_pointers b hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
(exists tag,has_word b(strlit "t")tag) /\gas_cell fin tx 0=gas_cell b tx 0 /\
(has_word b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx /\gas_cell fin tx 152=panSem.Word key /\lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(returning_sequence decode_recipient_choice _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(returning_sequence write_recipient _ c fin ret eq_refl Rest)as(after & Put & Tail).
assert(Choice:@record_prefix_frame 8 F decode_recipient_choice).
{ unfold decode_recipient_choice;apply ProofBatch0086.Qz1de1.prefix_if;unfold read_recipient_arm,width_call;
apply ProofBatch0086.Qz1de1.prefix_framed_call;try lia;[apply fixed_item_frame|apply to_item_frame]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & Prev).
assert(T:has_word c(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") decode_recipient_choice eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:has_word after(strlit "tx")tx)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact T).
assert(Pa:arena_pointers after hp fp sp)by(unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact Pc).
pose proof(recipient_tail_preserves_record after fin tx hp fp sp ret (mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
split;[exact(decoder_recipient_tag _ _ Read)|split].
- unfold gas_cell;rewrite Keep by lia.
rewrite(store_above c after _ _ (tx+n2w 152)%w (w2n tx+8)(mapped_preserved _ _ _ _ Read Mb)(increment_eval c _ tx (n2w 152) T)ltac:(lia) Put)by lia.
apply Prev;lia.
- intros Tag;destruct(setcode_recipient_value b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_ & key & W & Bounds).
destruct(stored_word c after _ (loc "w") _ key (increment_eval c _ tx (n2w 152) T) W Put)as(_ & Cell & _).
exists key;split;[eapply(returns_local_sound _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold gas_cell;rewrite Keep by lia;exact Cell.
Qed.
End Qz2d26.

Module Qz2d27.
Import Qz162.
Import Qz1de4.
Import Qzc39 Qz1de0.
Import Qz1de3.
Import Qz159.
Import Qz4da.
Import alignment.
Import Qzd87 Qz4bf Qz4be.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1dde Qz1de2 Qz1dd3 Qz65.
Local Example read_path:prefix_target recipient_mark [strlit "tx";strlit "lst"] after_slices=
Some(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark recipient_mark after_slices)=true /\
call_global_check heap_key(enabled decoder_heap_readers)(before_mark recipient_mark after_slices)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match after_slices with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq decode_recipient_choice(Seq write_recipient recipient_suffix).
Local Example arr_path:unique_route(spine_route recipient_mark after_arr) recipient_mark after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F) arr count:
code s=guest_table ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
caller_path recipient_mark at_recipient t after_slices s ->has_word t(strlit "arr")arr.
Proof.
intros C L P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route recipient_mark after_arr)after_slices s at_recipient t)in Path.
destruct Path as(q & u & [= <-] & Edge & Tail).
assert(A:has_word u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn [eval]in H;rewrite L in H;injection H as <- end;apply bind_same. }
unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "arr") u t arr_path eq_refl (child_code _ _ _ _ C Edge) Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F) arr count fields:
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
has_word s(strlit "nfields")fields ->caller_path recipient_mark at_recipient t after_slices s ->count=fields.
Proof.
intros L N P;pose proof(caller_follows_spine _ _ _ _ _ P)as Path.
destruct Path as(q & u & [= <-] & Edge & q' & v & [= <-] & Check & Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields)) then n2w 1 else n2w 0)= (n2w 0:word 64))) then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F) name body pc params sh (p rem:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->
lookup_code guest_table name [ValWord p;ValWord rem]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F) args params sh h f sp p rem out:
mapped en ->arena_pointers en h f sp ->ordered_arenas h f sp ->w2n p+w2n rem<=w2n h ->
args=[ValWord p;ValWord rem] ->
lookup_code guest_table slices_name args=Some(function_body guestFn_rlp_list_to_slices,(params,sh)) ->
evaluate(function_body guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->
exists count,out=panSem.RStruct[ValWord h;ValWord count] /\bounded_descriptors mid h (w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound -> Look Run.
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args (dec_clock en) _ _ _ _ _ p rem Fn Look)as(Par & Length).
exact(returned_slice_descriptors (set_locals params(dec_clock en)) mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(binding_name "tx")[strlit "p";strlit "len"]rlp_decoder=Some transaction_alloc.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz2d23 Qz2d24 Qz2d26.
Theorem allocated_recipient_with_tag {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists b pre tx arr count j,reached rlp_decoder s slices_binding b /\reached rlp_decoder s decode_recipient_choice pre /\has_word pre(strlit "tx")tx /\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
has_word pre(strlit "arr")arr /\has_word pre(strlit "k")(n2w j) /\3<=j<=5 /\j<w2n count /\(forall p len base,has_word s(strlit "p")p ->has_word s(strlit "len")len ->heap_ptr_at s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx /\w2n tx+400<=w2n arr /\envelope_top b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->bounded_descriptors pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi (tab:word 64),
bounded_descriptors pre arr (w2n count) lo hi ->hi+7<=w2n tab ->
exists key,ret=ValWord tx /\gas_cell t tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab) /\
(gas_cell t tx 0=Word(n2w 4) -> lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as (First & Second & _ & Heap2 & _);destruct read_checks as(Third & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) P O L Alloc) as (-> & Room & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")tx) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next tx(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid h f sp' out Mb Pb Ob Slices) as (n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & BelowSlice) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
destruct(checked_prefix_path _ _ _ _ read_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path3 Third M2 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P2 O2))))) as (hp & ff & ss & P3 & O3).
pose proof(prefix_heap_slot _ _ _ _ _ Path3 (proj1 M2) Heap3) as H2.
assert(Hp:hp=heap_next h(n2w(w2n n*16))) by (pose proof(proj1 P3) as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp)) in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp)) in H;rewrite(proj1 P2) in H;injection H;auto).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp) by (change(w2n(n2w 400:word 64)) with 400 in Room;subst h hp;lia).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
(* Recover the exit frames of the two successful declaration calls. *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args) by congruence end;subst args'.
assert(FnEq:fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(ParamEq:params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct reflected_field_count as(_b & Fields & ->).
destruct(Fields F first b Logic.I Path2)as(nf & Name & NF).
assert(NF2:has_word second(strlit "nfields")nf)by(unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct reflected_recipient_index as(_b & Index & ->).
destruct(Index F second pre Logic.I Path3)as(i & Ki & IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _ (or_intror(or_introl eq_refl)));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:has_word pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n (proj1 M2));[unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+ intros src bytes base PS LS Base Pos Bound.
pose proof(checked_path_slots _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:has_word first(strlit "p")src)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "p")(or_introl eq_refl));exact PS).
assert(LF:has_word first(strlit "len")bytes)by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs (strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(prefix_heap_slot _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(envelope_slice_origin F first b src bytes M1 PF LF Pos Bound Path2)]].
+ intros p rem V1 V2 Range;cbn [extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence) Known Slices)as(num & Num & Rows);injection Num as <-.
apply(read_prefix_descriptors second pre tx h (w2n n) (heap_next h(n2w(w2n n*16))) f sp' _ _ M2 P2 O2);[unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+ intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)as(key & Ret & W & Bounds).
pose proof(f_equal fst (eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold gas_cell;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(typed_recipient_choice_returns pre last ret tx h (w2n i) (w2n n) lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki) Rows J Limit Al P3 O3 Before)
as((tag & NameTag) & Field & Fixed).
assert(Tsecond:has_word second(strlit "tx")tx)by(unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(tag_at_recipient_choice second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite <-Hp) Path3)as(Header & Local).
assert(TagB:has_word b(strlit "t")tag).
{ unfold has_word in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(slices_transaction_tag first b tx tag (proj1 M1) Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold gas_cell in Is4;rewrite EndMem in Is4.
change(gas_cell last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(gas_cell b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' & _ & W' & Lower & Upper);rewrite W in W';injection W' as <-;auto.
Qed.






Theorem decoder_recipient_with_type {F}(s t:state 64 F) ret src bytes base:
mapped s ->guest_arenas s ->has_word s(strlit "p")src ->has_word s(strlit "len")bytes ->
heap_ptr_at s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->
evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n src<=w2n key /\w2n key+27<=w2n src+w2n bytes+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(allocated_recipient_with_tag s t ret M A Run)as(b & pre & tx & arr & n & j & _ & _ & _ & _ & _ & _ & _ & _ & Origin & Cells & Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> & Room & flag & data & sz & tail & Top & Lower & End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _ (n2w limit)(Cells data sz V1 V2 ltac:(lia)) ltac:(rewrite End,Cast;reflexivity ||lia))as(key & Ret & W & Bounds & Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D & E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End Qz2d27.

Module Qz2d28.
Import Qz162.
Import Qz1de4.
Import Qzc39 Qz1de0.
Import Qz1de3.
Import Qz159.
Import Qz4da.
Import alignment.
Import Qzd87 Qz4bf Qz4be.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1dde Qz1de2 Qz1dd3 Qz65.
Import Qz2d27.
Local Lemma transaction_input_locals {F}(en:state 64 F) name body pc params sh (p len:word 64):
FLOOKUP guest_table name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->
lookup_code guest_table name [ValWord p;ValWord len]=Some(pc,(params,sh)) ->
has_word(set_locals params en)(strlit "p")p /\has_word(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma returning_envelope_nonempty {F}(s t:state 64 F) len rv:
has_word s(strlit "len")len ->evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite <-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in rlp_decoder with Seq ?p ?q=>destruct(seq_return_after p q s t rv (Qze6.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) p eq_refl) Run)as(u & Guard & _) end.
rewrite evaluate_eqn in Guard;cbn [evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;
repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem transaction_recipient_with_type {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7) /\
(gas_cell t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn [extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(transaction_input_locals (dec_clock caller) _ _ _ _ _ p len Fn L)as(Pin & Lin).
destruct(Aren)as(hp & fp & sp & Ptr & Ord).
assert(Ain:guest_arenas(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(decoder_recipient_with_type (set_locals ls(dec_clock caller)) child _ p len base M Ain Pin Lin H (returning_envelope_nonempty _ _ _ _ Lin Call) Fit Call).
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.
Theorem transaction_recipient_in_input {F}(s t:state 64 F)rv p len base:
mapped s ->guest_arenas s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
heap_ptr_at s base ->w2n p+w2n len<=w2n base ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base /\gas_cell t base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(transaction_recipient_with_type s t rv p len base M Aren P Len H Fit Run)as(key & V & W & B & _);exists key;auto.
Qed.
End Qz2d28.

Module Qz2d29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Definition iteration_pointer_address:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition iteration_length_address:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma iteration_span_arguments {F}(s:state 64 F) arr n j pl vs:
has_word s(strlit "ptxs")arr ->has_word s(strlit "i")(n2w j) ->j<n ->
descriptors_below_payload s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->
exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p & len & P & L & _ & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s iteration_length_address=Some(ValWord(tx_length_cell arr j))).
{ cbn[iteration_length_address scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;
change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One iteration_length_address))as[b|]eqn:B;[|discriminate].
pose proof(successful_descriptor_load s _ _ _ _ Pa P A)as ->;pose proof(successful_descriptor_load s _ _ _ _ La L B)as ->;injection Args as <-;exists p,len;auto.
Qed.
End Qz2d29.

Module Qz2d2a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a.
Theorem decoder_before_dispatch_binding {F}(start u:state 64 F):mapped start ->reached Qz1d.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1d.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz7e.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
FLOOKUP(locals u)(strlit "tx")=Some rv /\ globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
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
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2d2a.

Module Qz2d2b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qz436 Qzc93 Qz2d28 Qzc7a Qz2d29 Qzbf2.
Import Qz198c Qz2d2a.
Theorem dispatch_decoder_recipient_with_type {F}(start u:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_call u ->
(forall iter,reached Qz1d.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1d.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
(gas_cell u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Qz2d2a.decoder_before_dispatch_binding start u M R)as(iter & ls & rv & last & At & Path & Enter & Run & Tx & G & Mem & Dom & I).
destruct(Bounds iter At Path)as(arr & n & j & pl & base & Arr & Ord & J & Rows & Aren & Hp & Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs & Args & L & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Ord J Rows Args)as(p & len & -> & End).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(Qz2d28.transaction_input_locals (dec_clock iter) _ _ _ _ _ p len Fn L)as(P & Len).
assert(Ain:guest_arenas(set_locals ls(dec_clock iter)))by(destruct Aren as(h & f & sp & Gs & Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(transaction_recipient_with_type (set_locals ls(dec_clock iter)) last rv p len base Mi Ain P Len Hp ltac:(lia) Run)as(key & -> & Cell & Safe & Typed).
destruct Aren as(old & fp & sp & Ptr & OrdA);unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(Rows j J)as(q & bytes & _ & _ & Low & High).
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp _ (n2w 0) Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia) Run)
as(next & Last & OrdN & Room & _).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold gas_cell in *;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold gas_cell;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold arena_pointers;rewrite G;exact Last|auto].
Qed.

Theorem dispatch_decoder_recipient_span_on_path {F}(start u:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_call u ->
(forall iter,reached Qz1d.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1d.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base /\w2n key+20<=w2n p+w2n len) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_with_type start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & _ & Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.

Theorem dispatch_decoder_recipient_on_path {F}(start u:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_call u ->
(forall iter,reached Qz1d.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter) ->
exists iter p len base key,reached tx_iteration iter tx_call u /\reached Qz1d.entry_call start tx_iteration iter /\
extra.OPT_MMAP (eval iter) decode_args=Some[ValWord p;ValWord len] /\heap_ptr_at iter base /\
has_word u(strlit "tx")base /\gas_cell u base 152=panSem.Word key /\
(key=n2w 0 \/w2n p<=w2n key /\w2n key+27<=w2n base) /\
w2n sponge_frontier<=w2n base /\exists next fp sp,arena_pointers u next fp sp /\ordered_arenas next fp sp /\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(dispatch_decoder_recipient_span_on_path start u M R Bounds)
as(iter & p & len & base & key & Path & At & Args & Hp & Tx & Cell & K & Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low & High & _)];auto|exact Rest].
Qed.
End Qz2d2b.

Module Qz2d2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzc7c Qz195.
Import Qz399 Qz436 Qz162 Qz46.
Definition process_recipient_layout {F}(s:state 64 F) tx key:=
has_word s(strlit "tx")tx /\gas_cell s tx 152=panSem.Word key /\
(key=n2w 0 \/w2n key+27<=w2n tx) /\w2n sponge_frontier<=w2n tx /\
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp.
End Qz2d2c.

Module Qz2d2d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzc7c Qz195.
Lemma process_call_transaction {F}(s en:state 64 F) tx:
code s=guest_table ->has_word s(strlit "tx")tx ->child_run tx_call s tx_body en ->has_word en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold tx_call in Edge;inversion Edge;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _)end.
cbn [extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
reflexivity.
Qed.
End Qz2d2d.

Module Qz2d2e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qz31c Qz2d2b Qz2d29 Qz198c Qzc7c Qz2d2c Qz2d2d Qz436.

Lemma bounded_iteration_pointer {F}(s:state 64 F)p len:
iteration_input_bounded s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->
w2n sponge_frontier<=w2n p.
Proof.
intros(arr & n & j & pl & base & Arr & I & J & Rows & _) Args.
destruct(Rows j J)as(ptr & size & P & L & Floor & Range).
assert(Pa:eval s iteration_pointer_address=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(indexed_eval s _ _ arr (n2w j) 16 Arr I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One iteration_pointer_address;panLang.Load One iteration_length_address]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One iteration_pointer_address))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One iteration_length_address))as[b|];[|discriminate].
rewrite(successful_descriptor_load s _ _ _ _ Pa P A)in Args;injection Args as -> _;exact Floor.
Qed.

Theorem process_recipient_warming_origin {F}(start en:state 64 F) lower (floor:N):
mapped start ->reached Qz1d.entry_call start tx_body en ->
lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp) ->
exists tx key,floor<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Bounds;destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(OnPath:forall iter,reached Qz1d.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->
iteration_input_bounded iter /\forall hp,heap_ptr_at iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_on_path start u M At (fun iter Site To=>proj1(OnPath iter Site To)))
as(iter & p & len & tx & key & To & Site & Args & Hp & Tx & Cell & K & Low & hp & fp & sp & Ptr & Ord & Fit).
destruct(OnPath iter Site To)as(Bd & Size).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr & n & j & pl & base & _ & _ & _ & _ & (h & f & sp0 & P & O) & _).
unfold heap_ptr_at in Hp;rewrite(proj1 P)in Hp;injection Hp as <-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(process_call_transaction u en tx (proj1(path_mapped _ _ _ _ M At)) Tx Edge)|].
split;[unfold gas_cell in *;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto].
Qed.



Theorem creation_recipient_excludes_setcode {F}(start en:state 64 F) lower tx:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->gas_cell en tx 152=panSem.Word(n2w 0) ->gas_cell en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
assert(Bounds:forall iter,reached Qz1d.entry_call start tx_iteration iter ->reached tx_iteration iter tx_call u ->iteration_input_bounded iter).
{ intros iter Site To;apply Input;[pose proof(path_clock_bound _ _ _ _ To);lia|exact Site]. }
destruct(dispatch_decoder_recipient_with_type start u M At Bounds)as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & _ & Typed & _).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold has_word in Name,Bound;rewrite Name in Bound;injection Bound as <-.
unfold gas_cell in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as <-.
specialize(Typed Is4);pose proof(bounded_iteration_pointer iter p len (Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n sponge_frontier)with 2701132496 in Floor;lia.
Qed.
End Qz2d2e.

Module Qz2d2f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import alignment.
Import Qz19a3 Qzd55 Qzd24 Qz40a Qz2d2e Qz2d2c Qz198c Qz436.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1d.entry_call start lower.
Hypothesis P:saved_pair_words Qz1d.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.

Lemma guarded_iteration iter:reached Qz1d.entry_call start tx_iteration iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
apply(guarded_transaction_frame first bo arr pl rows n bs ws head (dec_clock head) eq_refl).
refine(prior_iteration_invariant start lower guard (guarded_transaction_frame first bo arr pl rows n bs ws) _ Body init head j M R Hist _ (Seed init R)).
- intros u v rv Site Run T (Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
+ intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.

Theorem guarded_decoder_origin en:
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
exists tx key,w2n arr+128<=w2n tx /\process_recipient_layout en tx key /\aligned 3 tx /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key).
Proof.
intros At Cut Input;apply(process_recipient_warming_origin start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(guarded_iteration iter Site Time)as(_ & [Out _] & _).
destruct Out as(h & buf & block & tab & _ & _ & _ & _ & (_ & _ & (top & Ptr & Bound) & _) & _).
intros hp H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Guarded.
End Qz2d2f.

Module Qz2d30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import alignment.
Import Qz19a3 Qzd55 Qzd24 Qz40a Qz2d2e Qz2d2c Qz198c Qz436.
Import Qz2d2f Qz184d Qzb38 Qz17dc Qz511 Qzbe8 Qz2208.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1d.entry_call start lower.
Hypothesis P:saved_pair_words Qz1d.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.



End Guarded.
End Qz2d30.

Module Qz2d31.
Import Qz2b7.
Import Qz2ff.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz4b8.
Import Qzb2 Qz71 Qz2c8 Qz29a Qz29c Qz70 Qzca Qz3e.
Import alignment.
Import Qzc8f Qz1dde Qz1ddf Qz10d2 Qz321 Qz4be Qz4bf Qz17dc.
Import Qz18c2 Qz1242 Qz1240 Qz39e.
Import Qz1de0 Qz18c1 Qza8 Qz29b.
Definition clear_tx:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition save_input off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:after_tx_alloc=Seq clear_tx(Seq(save_input 384(strlit "p"))(Seq(save_input 392(strlit "len"))after_source_extent)).
Proof. reflexivity. Qed.

Theorem clear_access_fields {F}(s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->evaluate(clear_tx,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\zero_words_before t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & v & mid & Args & Look & Run & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
destruct(clear_word_call s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity) eq_refl (proj1 M) Look Al ltac:(pose proof(w2n_lt hp);lia) Run)as(G & _).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
refine(zeroed_word_range 400 (set_locals (FEMPTY |++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s)) mid tx v ltac:(vm_compute;reflexivity) eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia) Run).
Unshelve. all:unfold has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem envelope_access_fields {F}(s b:state 64 F) tx hp fp sp ptr len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->aligned 3 tx ->
w2n tx+400<=w2n hp ->has_word s(strlit "p")ptr ->has_word s(strlit "len")len ->
caller_path(binding_name "lst")slices_binding b after_tx_alloc s ->
forall off,off=208 \/off=216 ->gas_cell b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u & Clear & Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v & PutP & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w & PutN & Tail).
destruct(clear_access_fields s u tx hp fp sp M A O T Al Fit Clear)as(Gu & Lu & Zero).
assert(Tu:has_word u tx_key tx)by(unfold has_word;rewrite Lu;exact T).
assert(Pu:has_word u(strlit "p")ptr)by(unfold has_word;rewrite Lu;exact Ptr).
destruct(stored_word u v _ (Var Local(strlit "p")) _ ptr (increment_eval _ _ _ (n2w 384) Tu) Pu PutP)as(_ & _ & Kp).
destruct(store_keeps_bindings _ _ _ _ PutP)as(Lv & Gv).
assert(Tv:has_word v tx_key tx)by(unfold has_word;rewrite Lv;exact Tu).
assert(Nv:has_word v(strlit "len")len)by(unfold has_word;rewrite Lv,Lu;exact Len).
destruct(stored_word v w _ (Var Local(strlit "len")) _ len (increment_eval _ _ _ (n2w 392) Tv) Nv PutN)as(_ & _ & Kn).
destruct(store_keeps_bindings _ _ _ _ PutN)as(Lw & Gw).
assert(Tw:has_word w tx_key tx)by(unfold has_word;rewrite Lw;exact Tv).
assert(Aw:arena_pointers w hp fp sp)by(unfold arena_pointers;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(mapped_preserved _ _ _ _ PutN(mapped_preserved _ _ _ _ PutP(mapped_preserved _ _ _ _ Clear M))).
destruct(before_mark_state _ _ _ _ _ Tail)as(z & Run & Same).
destruct(checked_envelope_header_cells w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate) Fit Run)as(_ & Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory b),(Keep (tx+n2w off)%w ltac:(lia) ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz2d31.

Module Qz2d32.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz68 Qz65 Qzc39 Qz123d Qz3e Qz18c1 Qz1ca4.
Example nfields_range:pvrange(strlit "nfields")(binding_name "lst")after_tx_alloc 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.

Import Qz2d31.
Theorem decoder_list_fields_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(second last:state 64 F) tx h cnt fp sp,(forall off,off=208 \/off=216 ->gas_cell second tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s after_slices second /\
evaluate(after_slices,second)=(Some(panSem.Return rv),last) /\memory_globals t=memory_globals last /\mapped second /\
has_word second(strlit "tx")tx /\w2n tx+400<=w2n h /\
FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\
bounded_descriptors second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h /\
arena_pointers second(heap_next h(n2w(w2n cnt*16)))fp sp /\ordered_arenas(heap_next h(n2w(w2n cnt*16)))fp sp /\
w2n h+w2n cnt*16<=w2n(heap_next h(n2w(w2n cnt*16))) /\
(forall w,has_word second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:guest_arenas s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er & ea & shb & eb & Sh);pose proof E as E0;rewrite Sh in E0.
destruct(after_raise_guard _ _ _ _ _ _ _ E0)as(G0 & _);intro Z;subst n.
cbn[eval]in G0;unfold has_word in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as (First & Second & Third & Heap2 & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_keys _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & Slots1 & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
pose proof(prefix_heap_slot _ _ _ _ _ Path1 (proj1 M) tx_alloc_heap) as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P) as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx)) in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx)) in H;rewrite(proj1 P0) in H;injection H;auto. }
subst tx.
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
assert(Pa:has_word a(strlit "p")src)by(unfold has_word;rewrite(Slots1 _ (or_introl eq_refl));exact Ps).
assert(La:has_word a(strlit "len")n)by(unfold has_word;rewrite(Slots1 _ (or_intror(or_introl eq_refl)));exact Ls).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated hp0 fp sp v (proj1 Ma) P O L Alloc) as (-> & RoomT & P1 & O1 & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")hp0) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:has_word first(strlit "p")src) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:has_word first(strlit "len")n) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Zero:forall off,off=208 \/off=216 ->gas_cell b hp0 off=panSem.Word(n2w 0)).
{ refine(envelope_access_fields first b hp0 (heap_next hp0(n2w 400)) fp sp src n M1 P1 O1 T1
(proj1(proj2(proj2(proj2(proj2(proj2 O)))))) _ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next hp0(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")hp0) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
pose proof(pvrange_sound(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as NFb.
(* the decoded top item at the slices binding *)
destruct after_tx_alloc_shape as(mr & ma & s1a & s1b & s2a & s2b & e1 & sh1 & sh2 & e2 & sh3 & e3 & g1 & rest1 & g2 & er & ea & st3a & st3b & eg & ega & Sh2 & Fp & Fl & Fr & _).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1 & Mz & Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2 & St1 & Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3 & St2 & Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1 & _ & Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2 & _ & Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3 & _ & Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y & Disp & Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2 & St3 & Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3 & Gd & Q9).
pose proof(path_at _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:has_word u1(strlit "p")src)by(unfold has_word;rewrite(Qz3e.framed_sound _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:has_word u1(strlit "len")n)by(unfold has_word;rewrite(Qz3e.framed_sound _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(store_keeps_bindings _ _ _ _ St1)as(K1 & _);destruct(store_keeps_bindings _ _ _ _ St2)as(K2 & _).
destruct(store_keeps_bindings _ _ _ _ St3)as(K3 & _).
assert(Mu3:mapped u3)by exact(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1(mapped_preserved _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:has_word x(strlit "p")src)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:has_word x(strlit "len")n)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(dispatch_top x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st & rm & tv & Ty & Fs & Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n /\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite frame_slot_offset by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(full_slice_endpoint st rm tv Fs ltac:(lia))as(flag & ta & tm & -> & Lo & Sum).
(* the field table *)
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as <-.
pose proof Look as Look';change slices_name with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:has_word c(strlit "p")ta)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c(strlit "len")tm)by(unfold c,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(returned_slice_descriptors c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia) Slices)as(cnt & -> & D).
destruct(bounded_slices_frame c mid _ f sp' _ Mb Pb Ob Slices) as (cnt' & Eq & _ & SliceRoom & P2 & O2 & (_ & _ & Old) & _).
injection Eq as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ c _ _ Slices Mb).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (ex2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as <-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as <- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as <-.
exists second,z3,hp0,(heap_next hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(descriptors_widen second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,has_word in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End Qz2d32.

Module Qz2d33.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qz398 Qz399 Qz39c.

Lemma record_cells_distinct p i:w2n p+w2n i*24+24<=dimword 64 ->
(indexed_word p i 24+n2w 8)%w<>(indexed_word p i 24+n2w 0)%w /\(indexed_word p i 24+n2w 16)%w<>(indexed_word p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(record_after_base p i 0 Room ltac:(lia))as A0;pose proof(record_after_base p i 8 Room ltac:(lia))as A8;
pose proof(record_after_base p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.

(* finish_record stores the address local in the offset-0 cell of row i *)
Lemma finish_record_address {F} (s t:state 64 F) p i addr keys count:
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
has_word s(strlit "keys")keys ->eval s slot_count=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(finish_record,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(normal_decl _ _ _ _ _ _ E) as (base & last & A & Rest & ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base) in A;rewrite(indexed_eval _ _ _ _ _ _ P I) in A;injection A as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (u & First & T);destruct(seq_done _ _ _ _ T) as (v & Second & Remaining).
destruct(seq_done _ _ _ _ Remaining) as (z & Third & End).
assert(R:has_word start(strlit "rec")(indexed_word p i 24)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word start(strlit "addr")addr) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu;pose proof(proj1(store_keeps_bindings _ _ _ _ Second)) as Lv.
assert(Ru:has_word u(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lu;exact R).
assert(Rv:has_word v(strlit "rec")(indexed_word p i 24)) by (unfold has_word;rewrite Lv;exact Ru).
assert(K:has_word u(strlit "keys")keys) by (unfold has_word;rewrite Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v slot_count=Some(ValWord count)) by (rewrite(same_count_field v s ltac:(rewrite Lv,Lu;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(stored_word _ _ _ (loc "addr") _ addr (increment_eval _ _ _ (n2w 0) R) Addr First) as (_ & W0 & _).
destruct(stored_word _ _ _ (loc "keys") _ keys (increment_eval _ _ _ (n2w 8) Ru) K Second) as (_ & _ & F8).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) Rv) Ct Third) as (_ & _ & F16).
destruct(assignment_state _ _ _ _ End) as (new & _ & ->).
destruct(record_cells_distinct p i Room)as(D8 & D16).
change(memory z(indexed_word p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.

Theorem keys_bind_address {F} (s t:state 64 F) p i addr:
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->has_word s(strlit "addr")addr ->
w2n p+w2n i*24+24<=dimword 64 ->
evaluate(keys_bind,s)=(None,t) ->memory t(indexed_word p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & sh & val & mid & last & Args & Look & Call & Body & ->).
change(OPT_MMAP(eval s)[Panop Mul[slot_count;Const(n2w 32)]]=Some args) in Args;cbn [OPT_MMAP eval] in Args.
destruct(eval s slot_count) as [[[count]| |]|] eqn:Count;try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(Size:has_word child(strlit "n")(count*n2w 32)%w) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return child mid _ _ (proj1 M) Size Call) as (base & _ & _ & _ & -> & _ & _).
rewrite keys_shape in Body;destruct(normal_decl _ _ _ _ _ _ Body) as (v & u & [= <-] & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(seq_done _ _ _ _ Both) as (z & Loop & Finish).
assert(K:has_word start(strlit "keys")base) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start slot_count=Some(ValWord count)) by (rewrite(same_count_field start s ltac:(unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,Qz3e.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k) by (intros k Ok;exact(Qz3e.framed_sound k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(indexed_word p i 24+n2w 0)%w=panSem.Word addr);apply(finish_record_address z u p i addr base count);try assumption.
- unfold has_word;rewrite(Kept (strlit "recs") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold has_word;rewrite(Kept (strlit "i") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold has_word;rewrite(Kept (strlit "addr") eq_refl);unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold has_word;rewrite(Kept (strlit "keys") eq_refl);exact K.
- rewrite(same_count_field z start (Kept slot_key eq_refl));exact Ns.
Qed.

Import Qz67 Qz65 Qzc39 Qz1dd2 Qz5f.

Lemma raise_guard_none {F} g eid arg tail (s t:state 64 F):
evaluate(Seq (If g (Raise eid arg) panLang.Skip) tail,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;auto.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

Definition lst_slice_cell (off:N):exp 64:=
if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]
else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition lst_item_args:list(exp 64):=[panLang.Load One(lst_slice_cell 0);panLang.Load One(lst_slice_cell 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,access_outer=
DecCall(strlit "it")sh1(strlit "rlp_item")lst_item_args
(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip)
(DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)
(DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]
(DecCall(strlit "sl")sh4(strlit "tx_list_item")sla
(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa keys_bind)))))).
Proof. do 10 eexists;reflexivity. Qed.

Lemma slices_lookup:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the address stored at row i of decode_access_list lies inside the list item's descriptor range *)
Theorem outer_row_address {F}(s t:state 64 F) hp fp sp p i arr cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "recs")p ->has_word s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
bounded_descriptors s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->
evaluate(access_outer,s)=(None,t) ->
exists k,memory t(indexed_word p i 24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1 & e1 & a1 & sh2 & e2 & a2 & sh4 & sla & sh5 & soa & Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Body & ->).
destruct(Desc(w2n i)Ic)as(src & bytes & (Ps & Ls) & Low & _ & Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(lst_slice_cell 0)=Some(ValWord(slice_address arr i))).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(lst_slice_cell 8)=Some(ValWord(slice_address arr i+n2w 8)%w)).
{ cbn[lst_slice_cell N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold lst_item_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(lst_slice_cell 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(lst_slice_cell 8)))as[vb|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(a0 & ->);destruct(scalar_load_word _ _ _ S)as(b0 & ->).
pose proof(read_cell_word _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as <-.
rewrite(proj1 M)in Look.
destruct(item_slice_contained src bytes val hi(guest_item_slice src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))
as(tag & payload & size & total & -> & Above & _ & _ & _ & Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _ (n2w 0) ltac:(vm_compute;reflexivity) Look M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(raise_guard_none _ _ _ _ _ _ Body)as(_ & Body1).
destruct(normal_bind _ _ _ _ _ _ _ Body1)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & u2 & Args2 & Look2 & Call2 & Body2 & ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))
by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as <-.
assert(C1:code st1=guest_table)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:has_word c2(strlit "p")payload)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:has_word c2(strlit "len")size)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2 & -> & D2).
pose proof(mapped_preserved _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(raise_guard_none _ _ _ _ _ _ Body2)as(G2 & Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))
by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0 & n0 & Dz & L0 & _ & S0).
destruct(normal_bind _ _ _ _ _ _ _ Body3)as(vs3 & pc3 & ls3 & rt3 & val3 & z3 & u3 & Args3 & Look3 & Call3 & Body4 & ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as <-.
assert(C2:code st2=guest_table)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,fixed_bytes_lookup in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:has_word c3(strlit "arr")n1)by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:has_word c3(strlit "i")(n2w 0))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:has_word c3(strlit "width")(n2w 20))by(unfold c3,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(fixed_address_slice c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key & -> & K0 & K20).
pose proof(mapped_preserved _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(normal_bind _ _ _ _ _ _ _ Body4)as(vs4 & pc4 & ls4 & rt4 & val4 & z4 & u4 & _ & Look4 & Call4 & Body5 & ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=guest_table)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(normal_bind _ _ _ _ _ _ _ Body5)as(vs5 & pc5 & ls5 & rt5 & val5 & z5 & u5 & _ & Look5 & Call5 & Keys & ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=guest_table)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP guest_table _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_ && _)%bool in Look5;[injection Look5 as <- _ _|discriminate];exact(mapped_preserved _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:has_word st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:has_word st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:has_word st5(strlit "addr")key)by(unfold st5,st4,st3,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(keys_bind_address st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End Qz2d33.

Module Qz2d34.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qz398 Qz399 Qz39c.
Import Qz67 Qz65 Qzc39 Qz1dd2 Qz5f Qz2d33.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz3e.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz2200 Qz397 Qza6 Qza5 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b Qz97 Qz196.

(* decode_access_list: every decoded row address lies inside the list payload (p,len) it was decoded from *)
Theorem decoded_access_keys {F} (s t:state 64 F) ret hp fp sp src len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")src ->has_word s(strlit "len")len ->w2n src+w2n len<=w2n hp ->
evaluate(access_decoder,s)=(Some(panSem.Return ret),t) ->
exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\
keyed_rows t p(w2n count)(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ps,Ls;rewrite Ps,Ls in A;injection A as <-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st) in Call end.
assert(Pc:has_word c0(strlit "p")src)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c0(strlit "len")len)by(unfold c0,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returned_slice_descriptors c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' & Sl & D0).
destruct(bounded_slices_frame c0 mid _ _ _ _ M P0 O0 Call) as (n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
injection Sl as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(C:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[list_count_expr;panLang.Const(n2w 24)]]=Some args) in Args;cbn [extra.OPT_MMAP eval] in Args;destruct(eval bound list_count_expr) as [[[count]| |]|] eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound list_count_expr=Some(ValWord n)) by (unfold bound,list_count_expr;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=heap_next hp(n2w(w2n count*16))) in *.
destruct(alloc_array_call _ _ _ _ (dec_clock bound) allocated p fp sp array C At Ord Look Alloc) as (-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(Seq access_loop decoder_return,entry)=(Some(panSem.Return ret),end_)) in B.
assert(No:@return_spec F (fun _=>False) access_loop) by (intros st fin val Q;exact(ordinary_or_raise_sound access_loop eq_refl _ _ _ Q)).
destruct(seq_return_after access_loop decoder_return entry end_ ret No B) as (finish & Loop & Done).
assert(P:has_word entry(strlit "recs")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by (unfold entry,bound;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(heap_next p(count*n2w 24)%w)) by (split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound) by exact(mapped_preserved _ c0 _ _ Call M).
assert(Map:mapped entry) by exact(mapped_preserved _ (set_locals ls'(dec_clock bound)) _ _ Alloc MapB).
assert(Ne:eval entry list_count_expr=Some(ValWord count)) by (unfold list_count_expr in *;unfold entry;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(decoded_keys_budget entry finish _ _ _ Map P I Hp count Ne (N.le_0_l _) Loop) as (ws & q & Rows & _ & _ & Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872) in Bnd;lia. }
rewrite Size in Room.
assert(De:bounded_descriptors entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold bounded_descriptors,descriptor in *;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(heap_next p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count) Map P I Lst Ptr Ok De ltac:(lia)
ltac:(rewrite Length;cbn;lia) ltac:(lia) Bnd ltac:(lia) ltac:(lia))as(Keys & _).
assert(Mem:memory_globals end_=memory_globals finish).
{ rewrite evaluate_eqn in Done;cbn [decoder_return evaluate_body] in Done;destruct(eval finish _) in Done;[|discriminate Done];destruct(_ <=? _) in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
pose proof(returned_expression _ _ _ _ Done) as V.
assert(Pf:has_word finish(strlit "recs")p) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "recs") access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish list_count_expr=Some(ValWord count)).
{ unfold list_count_expr in *;cbn [eval] in Cnt |- *;rewrite(Qz3e.framed_sound (strlit "lst") access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn [decoder_return eval extra.OPT_MMAP] in V;fold(eval finish list_count_expr) in V;rewrite Pf,Nf in V;injection V as <-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia) ltac:(lia))as(k & W & K).
exists k;split;[|exact K].
change(memory end_(indexed_word p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(indexed_word p(n2w j)24));exact W.
Qed.
End Qz2d34.

Module Qz2d35.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qz398 Qz399 Qz39c.
Import Qz67 Qz65 Qzc39 Qz1dd2 Qz5f Qz2d33.

Lemma descriptors_frame {F}(s t:state 64 F) arr cnt lo hi:
bounded_descriptors s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->bounded_descriptors t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0 & n0 & (Pd & Nd) & R);exists p0,n0;split;[|exact R].
destruct(descriptor_offset arr j 8)as(A0 & A8).
assert(W0:w2n(slice_address arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply frame_slot_offset;lia).
assert(W8:w2n(slice_address arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply frame_slot_offset;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.

Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(indexed_word p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(record_after_base p(n2w j)0 ltac:(rewrite Jw;lia) ltac:(lia))as B;rewrite Jw in B;lia.
Qed.

Theorem decoded_rows_keys {F} p(s t:state 64 F) i ws:
decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,
mapped s ->has_word s(strlit "recs")p ->has_word s(strlit "i")i ->
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
bounded_descriptors s arr(w2n cnt)lo hi ->hi<=w2n hp ->
w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=window_budget 16 ->w2n p+limit*24<=w2n hp ->
w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(indexed_word p(n2w j)24+n2w 0)%w=panSem.Word k /\lo<=w2n k /\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(indexed_word p(n2w j)24+n2w 0)%w=memory s(indexed_word p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn [list.LENGTH] in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:window_budget 16<dimword 64) by (vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1) by (apply frame_slot_offset;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(outer_row_address(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key & Wk & Kl & Kh).
destruct(outer_arenas(dec_clock s) _ _ _ _ M Ptr O H) as (next & At & Ord & Grow).
assert(Pu:has_word u(strlit "recs")p) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "recs") access_outer eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))
by(rewrite(Qz3e.framed_sound (strlit "lst") access_outer eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(nested_stride_sound (strlit "i") access_outer 1 eq_refl (dec_clock s) i I) as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off [0;8;16] ->cell<>(indexed_word p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as [<-|[<-|[<-|[]]]];lia).
pose proof(record_after_base p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:bounded_descriptors u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(mapped_preserved _ (dec_clock s) _ _ H M) Pu Next Lu At Ord Du ltac:(lia) ltac:(lia) Lc Cap ltac:(lia) Below)
as(Tail & Earlier).
rewrite Inc in Tail,Earlier;split.
+ intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i) ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+ intros j J;rewrite(Earlier j ltac:(lia)).
apply(access_row_disjoint_cell(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.

Import Qz2200 Qz397 Qza6 Qza5 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b Qz97 Qz196.
Import Qz2d34 Qz1dd2 Qz39f Qz2203.

(* tx_list_item returns a payload inside its descriptor *)
Lemma list_item_slice {F}(s t:state 64 F) arr idx p n hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->
exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a /\w2n a+w2n m<=hi.
Proof.
intros M A I (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as(_ & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st) in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(returned_expression _ _ _ _ Done) as V;cbn [eval extra.OPT_MMAP] in V;rewrite It in V;cbn in V;injection V as <-.
exists addr,size;split;[reflexivity|split;lia].
Qed.

Lemma list_item_lookup:FLOOKUP guest_table(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(function_body guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma access_decoder_lookup:FLOOKUP guest_table(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(access_decoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

(* the access-list arm: the installed rows' addresses lie inside the transaction field descriptor range [lo,hi] *)
Theorem access_arm_keys {F}(s t:state 64 F) hp fp sp tx arr kk cnt lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->w2n tx+400<=w2n hp ->
has_word s(strlit "arr")arr ->has_word s(strlit "k")kk ->bounded_descriptors s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(access_list_arm,s)=(None,t) ->
exists p count,gas_cell t tx 208=panSem.Word p /\gas_cell t tx 216=panSem.Word count /\
keyed_rows t p(w2n count)(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ret & mid & last & Args & L & Call & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A,K;rewrite A,K in Args;injection Args as <-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite list_item_lookup in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:has_word c1(strlit "arr")arr)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:has_word c1(strlit "i")kk)by(unfold c1,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0 & n0 & Dd & L0 & _ & S0);rewrite n2w_w2n in Dd.
destruct(list_item_slice c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a & m & -> & Pa & Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp) by (change(8<=w2n hp);pose proof(proj1 O) as H;unfold sourceBase in H;lia).
destruct(protected_callee(strlit "tx_list_item")_ _ _ _ c1 mid _ (n2w 0) ltac:(vm_compute;reflexivity) L M Call _ _ _ Ptr O Low0)as(n1 & P1 & O1 & G1 & _).
pose proof(mapped_preserved _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(normal_bind _ _ _ _ _ _ _ Body) as (vs2 & pc2 & ls2 & sh2 & ret2 & mid2 & last2 & Args2 & L2 & Call2 & Body2 & ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))
by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as <-.
rewrite(proj1 M1:code bound=guest_table)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite access_decoder_lookup in L2';destruct(_ && _)%bool in L2';[injection L2' as <- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:has_word c2(strlit "p")a)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:has_word c2(strlit "len")m)by(unfold c2,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(decoded_access_keys c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p & count & -> & Keys).
destruct(decoded_access_layout c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' & count' & ws & Eq & _ & _ & _ & (next & _ & _ & (Hp1 & _) & Rows)).
injection Eq as <- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:has_word bound2(strlit "tx")tx)by(unfold bound2,bound,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))
by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(install_access_result bound2 last2 tx p count Tb Pair Body2)as(Base & Count & _ & Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply frame_slot_offset;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply frame_slot_offset;lia).
change(memory last2(indexed_word p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End Qz2d35.

Module Qz2d36.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Import Qzc8c Qzc8b.
Import Qzc8d Qz2200 Qz2204 Qz2d35 Qz2203 Qz65.

(* the decoder suffix after the access arm keeps every cell below the arena outside the blob, authorization and signature fields *)
Lemma after_access_keeps {F}(post last:state 64 F) ret tx tag next fp sp cell:
mapped post ->has_word post(strlit "tx")tx ->has_word post(strlit "t")tag ->arena_pointers post next fp sp ->ordered_arenas next fp sp ->
w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->
evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run) as (b & Blob & Tail).
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:has_word b(strlit "t")tag) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,arena_pointers b q fp sp /\ordered_arenas q fp sp /\w2n next<=w2n q /\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3)) as [->|Other].
- exact(blob_arm_preserves post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia) Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(blob_arm,post)=(None,post)) by (apply(other_tag_skips post tag (n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q & Q & Oq & Gq & Mb).
pose proof(mapped_preserved _ _ _ _ Blob M) as Mb'.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail) as (z & Auth & Done).
assert(Tz:has_word z(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4)) as [->|Other].
- destruct(authorizations_preserve_cell b z cell tx Mb' Tb Tagb ltac:(apply Out;lia) ltac:(apply Out;lia) Auth q fp sp Q Oq ltac:(lia))as(_ & _ & _ & _ & E);exact E.
- assert(SkipA:evaluate(tagged_arm,b)=(None,b)) by (apply(other_tag_skips b tag (n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb')) as Cz.
destruct(signature_record_outside z last tx ret cell ltac:(intros d D;apply Out;lia) Cz Tz Done)as(_ & Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.

(* the typed decoder exit with the access-list row keys inside the tx field descriptor range *)
Theorem typed_exit_keys {F}(pre post last:state 64 F) ret hp fp sp tx tag arr kk cnt lo hi:
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
has_word pre(strlit "arr")arr ->has_word pre(strlit "k")kk ->bounded_descriptors pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\located_keys last tx(fun k=>lo<=w2n k /\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(typed_exit_located pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val & Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(nonzero_access_arm _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm) as Table.
pose proof Arm as Arm';unfold optional_access in Arm';rewrite evaluate_eqn in Arm';cbn [evaluate_body eval] in Arm';rewrite Tag in Arm'.
cbn [ValWord asm.word_cmp] in Arm';rewrite (bool_decide_eq_false_2 _ Typed) in Arm'.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm'.
destruct(access_arm_keys pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p & count & B & C & Keys).
destruct Table as(p0 & n0 & ws0 & B0 & N0 & _ & _ & _ & (next & Ptr & Ord & (Start & Pn) & Region)).
rewrite B in B0;injection B0 as <-;rewrite C in N0;injection N0 as <-.
pose proof(mapped_preserved _ _ _ _ Arm M) as Mp.
assert(Tp:has_word post(strlit "tx")tx) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:has_word post(strlit "t")tag) by (unfold has_word;rewrite(Qz3e.framed_sound (strlit "t") optional_access eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(after_access_keeps post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite frame_slot_offset in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/ d=216 ->gas_cell last tx d=gas_cell post tx d).
{ intros d D;unfold gas_cell;assert(Dd:d<224)by lia.
apply(after_access_keeps post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite frame_slot_offset by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !frame_slot_offset in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as <-;rewrite C in Bn;injection Bn as <-.
intros j J;destruct(Keys j J)as(k & W & Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl & Rh).
pose proof(row_start_before_width p(n2w j) ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End Qz2d36.

Module Qz2d37.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Import Qzc8c Qzc8b Qzc8d Qz3a6.
Import Qzc8e.

Import Qz2204 Qzbe9 Qz3ad Qz4be Qz3a8 Qzbe7 Qzbe8 Qz65.
Local Opaque guest_table.

Import Qz2200 Qzc8a.
Theorem legacy_exit_keys {F}(pre post last:state 64 F) rv tx hp fp sp (P:word 64->Prop):
mapped pre ->arena_pointers pre hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
has_word pre(strlit "tx")tx ->has_word pre(strlit "t")(n2w 0) ->
gas_cell pre tx 208=panSem.Word(n2w 0) ->gas_cell pre tx 216=panSem.Word(n2w 0) ->
evaluate(optional_access,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->
rv=ValWord tx /\located_keys last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(optional_access,pre)=(None,pre)).
{ unfold optional_access;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as <-;rewrite following_access in Run.
destruct(returning_sequence blob_arm _ _ _ _ eq_refl Run)as(b & Blob & Tail).
assert(S3:evaluate(blob_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as <-.
destruct(returning_sequence tagged_arm _ _ _ _ eq_refl Tail)as(z & Auth & Done).
assert(S4:evaluate(tagged_arm,pre)=(None,pre))by(apply(other_tag_skips pre (n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as <-.
assert(Keep:forall k,k<288 ->rv=ValWord tx /\gas_cell last tx k=gas_cell pre tx k).
{ intros k K;refine(signature_record_outside pre last tx rv (tx+n2w k)%w _ (proj1 M) Tx Done).
Unshelve. intros d D E;apply(proj1(offset_equal tx k d ltac:(change(k<18446744073709551616);lia) ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R & B);destruct(Keep 216 ltac:(lia))as(_ & Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists (n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold arena_pointers;rewrite(signature_globals _ _ _ _ (proj1 M) Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as <-;intros j J;change(j<0)in J;lia.
Qed.
End Qz2d37.

Module Qz2d38.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz68 Qz65 Qzc39 Qz123d Qz3e Qz18c1 Qz1ca4.
Import Qz2d32 Qz18c2 Qz2d34 Qz2d36 Qz2204 Qz2d35 Qz943 Qz2c8 Qzc8b Qzc8d Qzc8e.

Example after_slices_shape:exists sh er ea rest2,after_slices=
Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst")))
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\
spine_framed(strlit "arr")mark_access(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")mark_access after_slices 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target mark_access[strlit "tx"]after_slices=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small rlp_decoder=true.
Proof. vm_compute;reflexivity. Qed.

Lemma guard_zero {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (bool_decide (w=n2w 0)) eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.

(* the access arm reads a word index k *)
Lemma arm_index {F}(pre post:state 64 F) tag:mapped pre ->has_word pre(strlit "t")tag ->tag<>n2w 0 ->
evaluate(optional_access,pre)=(None,post) ->exists kk,has_word pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold optional_access in Arm;rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Tag in Arm.
cbn [ValWord asm.word_cmp] in Arm;rewrite (bool_decide_eq_false_2 _ Nz) in Arm.
change(evaluate(access_list_arm,pre)=(None,post)) in Arm.
destruct(normal_bind _ _ _ _ _ _ _ Arm) as (vs & pc & ls & sh & ret & mid & last & Args & L & _).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),list_item_lookup in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(shaped_one vk(eq_sym Sk))as(kk & ->);exists kk;exact K.
Qed.

(* the access-list field descriptor at the actual optional_access state of a returning decoder *)
Import Qz2d37 Qz1de0.
Theorem decoder_access_field_cleared {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists(pre post last:state 64 F) tx hp fp sp,(forall off,off=208 \/off=216 ->gas_cell pre tx off=panSem.Word(n2w 0)) /\reached rlp_decoder s optional_access pre /\mapped pre /\
has_word pre(strlit "tx")tx /\arena_pointers pre hp fp sp /\ordered_arenas hp fp sp /\w2n tx+400<=w2n hp /\
evaluate(optional_access,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\
memory_globals t=memory_globals last /\
exists arr(cnt:word 64),has_word pre(strlit "arr")arr /\bounded_descriptors pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\
w2n src+w2n n<=w2n hp /\9<=w2n cnt /\(forall kk,has_word pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_list_fields_cleared s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)
as(second & last & tx & h & cnt & fp & sp & Zero & R3 & Body & Mem & M2 & Tx & TxRoom & Lst & D & SrcH & P2 & O2 & SliceRoom & NF).
set(hp:=heap_next h(n2w(w2n cnt*16)))in *.
pose proof(w2n_lt hp)as Hfit.
destruct(checked_prefix_path _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body) as (pre & last' & Path3 & R & Slots3 & End).
destruct(reached_good_locals small guest_small rlp_decoder s after_slices second(proj1 M)decoder_small W0 R3)as(W2 & _).
destruct(before_mark_state _ _ _ _ _ Path3)as(z & Run & Same).
destruct(checked_field_region second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia) Run)as(Pz & Keep).
assert(Pp:arena_pointers pre hp fp sp)by(unfold arena_pointers in *;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)
by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));exact Tx).
(* arr, the field-count guard, and k *)
destruct after_slices_shape as(sh & er & ea & rest2 & Sh & Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va & Eva & Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as <-.
pose proof(path_framed _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:has_word pre(strlit "arr")h)by(unfold has_word;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2 & G & _).
pose proof(guard_zero _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(pvrange_sound(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia))as Kr.
(* the descriptors survive the field prefix *)
assert(Dp:bounded_descriptors pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
destruct(returning_sequence optional_access after_access pre last' rv eq_refl End) as (post & Arm & Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold gas_cell;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(checked_access_header_cells second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate) ltac:(lia) Run)as(_ & W).
rewrite(W (tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite frame_slot_offset by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.




(* a returning typed decode_transaction_rlp installs row keys inside the decoded input (p,len) *)


Theorem rlp_all_keys {F}(s t:state 64 F) rv hp0 fp0 sp0 src n:
mapped s ->arena_pointers s hp0 fp0 sp0 ->ordered_arenas hp0 fp0 sp0 ->good_locals small s ->
has_word s(strlit "p")src ->has_word s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->
evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->
exists tx,rv=ValWord tx /\located_keys t tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(decoder_access_field_cleared s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)
as(pre & post & last & tx & hp & fp & sp & Zero & R & Mp & Tx & P & O & Before & Arm & Tail & Mem & arr & cnt & Ar & D & Hi & _ & Kc).
destruct(access_dispatch_word _ _ Arm)as(tag & Tag);exists tx.
assert(K:rv=ValWord tx /\located_keys last tx(fun k=>w2n src<=w2n k /\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(legacy_exit_keys pre post last rv tx hp fp sp _ Mp P O Before Tx Tag (Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl)) Arm Tail).
- destruct(arm_index pre post tag Mp Tag Nonzero Arm)as(kk & Id).
exact(typed_exit_keys pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n) Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(same_located_keys _ _ _ _ Mem(proj2 K))].
Qed.
End Qz2d38.

Module Qz2d39.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz68 Qz65 Qzc39 Qz123d Qz3e Qz18c1 Qz1ca4.
Import Qz2d32 Qz18c2 Qz2d34 Qz2d36 Qz2204 Qz2d35 Qz943 Qz2c8 Qzc8b Qzc8d Qzc8e.
Import Qz2d38 Qz1c7.

(* decode_transaction forwards its (p,len) to decode_transaction_rlp *)
Theorem transaction_decoder_entry {F}(s t:state 64 F) rv src n:
mapped s ->has_word s(strlit "p")src ->has_word s(strlit "len")n ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
exists(entry finish:state 64 F),evaluate(rlp_decoder,entry)=(Some(panSem.Return rv),finish) /\
mapped entry /\memory_globals entry=memory_globals s /\memory_globals t=memory_globals finish /\
has_word entry(strlit "p")src /\has_word entry(strlit "len")n /\good_locals small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (tx0 & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (rc & z & _ & T & ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st) in * end.
rewrite evaluate_eqn in T;cbn [evaluate_body] in T;rewrite fix_clock_evaluate in T.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in T;cbn [evaluate_body] in T.
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate T].
assert(C:code caller=guest_table) by apply M.
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_ && _)%bool in L';[injection L' as <- <- <-|discriminate L'].
pose proof(entry_good_locals small guest_small caller _ _ _ _ _ C L)as(Gl & _).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,has_word in *;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as <-;reflexivity. }
subst vs.
destruct(evaluate(rlp_decoder,set_locals _(dec_clock caller))) as [[res|] child] eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _) in T;[discriminate T|];destruct(is_valid_value _ _ _ _) in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn [evaluate_body eval set_kvar set_var set_locals locals] in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_ <=? _) in T;[injection T as <- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _) in T;[destruct(FLOOKUP _ _) in T|];try discriminate T;destruct(_ && _)%bool in T;[|discriminate T].
rewrite(evaluate_eqn (Raise _ _)) in T;cbn [evaluate_body] in T;destruct(FLOOKUP _ _) in T;[|discriminate T];destruct(eval _ _) in T;[|discriminate T];destruct(_ && _)%bool in T;discriminate T.
Qed.

(* the keyed row table of a returning typed decode_transaction over the input (p,len) *)



(* at the transaction iteration's decode_transaction call, with the decoded slice read from the transaction table *)
End Qz2d39.

Module Qz2d3a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qz31c Qz2d2b Qz2d29 Qzc7c Qz2d2c Qz2d2d Qz436.

Import Qz2d2e Qz2d2a Qz2d28 Qz2d39 Qz2d38 Qz2204 Qz2200 Qz198c Qz51 Qz399.
Import Qz184f Qz14f7 Qzc93 Qzdf8.
Theorem process_decoder_boundary_range {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz1d.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & Dom & I).
destruct(decoder_before_dispatch_binding start u M At)as(iter & ls & rv & last & Site & Path & Enter & Run & Tx & Gu & Mu & _).
assert(Time:lower<=clock iter)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(child_clock_bound _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr & n & j & pl & hp & Arr & Id & J & Rows & (old & fp & sp & Ap & O) & H & Fit).
pose proof(proj1 Ap)as Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs & Args & Look & Tick);destruct(iteration_span_arguments iter arr n j pl vs Arr Id J Rows Args)as(src & len & -> & End).
pose proof(bounded_iteration_pointer iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(Qz2d28.transaction_input_locals (dec_clock iter) _ _ _ _ _ src len Fn Look)as(Ps & Ls).
destruct(transaction_decoder_entry (set_locals ls(dec_clock iter)) last rv src len Mi Ps Ls Run)
as(rlp & finish & Dec & Mr & MG0 & MG1 & P & L & Good).
assert(A:arena_pointers rlp old fp sp)by(unfold arena_pointers;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(rlp_all_keys rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia) Dec)as(out & -> & K).
pose proof(process_call_transaction u en out (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Etx.
unfold has_word in Name,Etx;rewrite Etx in Name;injection Name as <-.
assert(EndMG:memory_globals en=memory_globals last)by(unfold memory_globals;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(same_located_keys finish en out _ (eq_trans EndMG MG1) K)as(Widths & Keys).
assert(Ar:guest_arenas(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(transaction_recipient_in_input (set_locals ls(dec_clock iter)) last (ValWord out) src len old Mi Ar Ps Ls (proj1 Ap) ltac:(lia) Run)
as(_ & Eq & _);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(decoder_block_floor iter en bs payload rows count bo array c old Catalog (proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(decoder_prior_word (set_locals ls(dec_clock iter)) last old fp sp (ValWord old) a Mi Ap O Hi Run)
as(next & _ & _ & _ & Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key & Word & Bnd);exists key;split;[exact Word|split;lia].
Qed.
End Qz2d3a.

Module Qz2d3b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qz31c Qz2d2b Qz2d29 Qzc7c Qz2d2c Qz2d2d Qz436.

Import Qz2d2e Qz2d2a Qz2d28 Qz2d39 Qz2d38 Qz2204 Qz2200 Qz198c Qz51 Qz399.
Import Qz184f Qz14f7 Qzc93 Qzdf8.
Import Qz2d3a.
Theorem process_decoder_boundary {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->
(exists iter,reached Qz1d.entry_call start tx_iteration iter /\lower<=clock iter /\
forall bo arr pl rows n bs c,prior_withdrawal_catalog iter bo arr pl rows n bs c ->represented_rows en bs(segments_below tx)) /\
located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(process_decoder_boundary_range start en lower tx M R Cut Input Name)as(Origin & Width & Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key & Word & Low & High);exists key;auto.
Qed.
Theorem process_access_row_keys {F}(start en:state 64 F)lower tx:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
has_word en(strlit "tx")tx ->located_keys en tx(fun key=>w2n sponge_frontier<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(process_decoder_boundary start en lower tx M R Cut Input Name)).
Qed.
End Qz2d3b.

Module Qz2d3c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qzcff Qz9b5 Qzd69 Qz1443 Qz1433 Qz14f7 Qz996.
Import Qz184e Qz184f.
Definition decoded_region (base top b:word 64)(bytes:N):=b=base /\bytes=w2n top-w2n base.
Theorem fresh_decoded_layout {F}(start pre m:state 64 F) lower bs pl rows n bo arr c base tx log buf:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock pre ->
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->represented_rows pre bs (segments_below base) ->
88<=w2n base ->(forall hp,heap_ptr_at pre hp ->w2n base+400<=w2n hp) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(decoded_region base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
pose proof Group as(h & os & fs & Hp & _ & _ & _ & TxEnd & _ & _ & Bl & Tr & _ & G & _).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old & _ & _);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes [-> ->];unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len [-> ->] Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_ & _ & Bind & Ready & New).
apply in_app_or in I as[I|I];unfold segment_apart.
+ right;exact(Sep tx old Bind Ready r I addr len Seg).
+ left;pose proof(New r I addr len Seg);lia.
Qed.
End Qz2d3c.

Module Qz2d3d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import alignment.
Import Qz19a3 Qzd55 Qzd24 Qz40a Qz2d2e Qz2d2c Qz198c Qz436.
Import Qz2d2f Qz184d Qzb38 Qz17dc Qz511 Qzbe8 Qz2208.
Import Qz2d30 Qz2d3b Qz2204 Qz16cd Qz16cc Qzbe7.
Import Qz2d3c Qz996 Qz1736 Qzd6a Qzd62 Qz399.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1d.entry_call start lower.
Hypothesis P:saved_pair_words Qz1d.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_fresh_decoded en m decoded ts log buf:
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->has_word en(strlit "tx")decoded ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
active_block_transaction_tables m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(guarded_decoder_origin start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)
as(obj & key & End & (Tx & Cell & K & Floor & h & fp & sp & Ap & Ord & Room) & _).
unfold has_word in Name,Tx;rewrite Name in Tx;injection Tx as <-.
destruct(process_decoder_boundary start en lower decoded M At Cut Input Name)as((it & Seen & Time & Blocks) & _).
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_ & [_ Catalog] & _).
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_ & [_ Current] & _).
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
apply(fresh_decoded_layout start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh (Current ws eq_refl)
(Blocks bo arr pl rows n bs ws (Catalog ws eq_refl))).
- change (2701132496<=w2n decoded) in Floor;lia.
- intros hp H;unfold heap_ptr_at in H;rewrite(proj1 Ap)in H;injection H as <-;exact Room.
- exact Group.
Qed.
End Guarded.
End Qz2d3d.

Module Qz2d3e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qzcff Qz9b5 Qzd69 Qz1443 Qz1433 Qz14f7 Qz996.
Import Qz184e Qz1875.
Lemma active_gap_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->block_receipt_rows s bs bo arr.
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & ND & Gr & Range) Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(bound_instance_list_unique s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _ (or_introl I)) b len Seg).
Qed.
Definition include_receipt (extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=
extra b len \/ (b=bo /\len=receipt_region_size bo arr).
Lemma include_receipt_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
w2n bo<=w2n arr ->active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf (include_receipt extra bo arr) s.
Proof.
intros(G & Bounds & Apart) Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_ & Fits & Sep).
split;[exact G|split].
- intros h H b len [I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k [Q|Q] Seg;
[exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End Qz2d3e.

Module Qz2d3f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Local Abbreviation price := (binding_name "price").

Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz996 Qz198c Qz1c7 Qz3a6 Qzc7a Qz14f7 Qzd6e.
Definition decoded_account_regions bs pl rows n bo arr ts log buf decoded b len :=
high_account_regions bs pl rows n bo arr ts log buf b len \/decoded_region decoded ts b len.

Lemma decoded_account_layout {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_region decoded ts)s ->
ordinary_mark_layout bs pl rows n bo arr ts log buf(decoded_account_regions bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G & Range & Sep).
destruct(high_account_layout s bs pl rows n bo arr ts log buf G)as(_ & RangeH & SepH).
split;[exact G|split].
- intros h H b len [I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k [A|A];
[exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.

Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Definition receipt_decoded_regions bs pl rows n bo arr ts log buf decoded :=
include_receipt(decoded_account_regions bs pl rows n bo arr ts log buf decoded)bo arr.
End Qz2d3f.

Module Qz2d40.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qz220b Qz1873.
Import Qz2cf9 Qz2d22 Qz2d3f Qz2d3c Qz2cf2.
Import Qz2d3e Qz1822.
Theorem price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:
let reg:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bo<=w2n a ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len [[[[_ H]|[-> _]]|[-> _]]|[-> _]];lia).
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;split;[apply Qzdf9.active_key_region|exact H]. }
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qz2d40.

Module Qz2d41.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Open Scope N_scope.
Local Opaque guestAst guest_table.


(* The row addresses come from the decoder. Keep their original heap ceiling
   even when transaction setup advances the heap pointer. *)
Definition decoded_key_band {F}(s:state 64 F) (tx top:word 64) :=
w2n tx+400<=w2n top /\
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word p(n2w j)24)+8<=w2n top.

Lemma entry_key_band {F}(s:state 64 F) tx top P :
heap_ptr_at s top ->w2n tx+400<=w2n top ->located_keys s tx P ->decoded_key_band s tx top.
Proof.
intros Hp Fit (L & _);split;[exact Fit|].
intros p n B C j J;destruct(row_key_cell_bounds s tx p n j L B C J)as(h & fp & sp & (H & _) & _ & _ & End).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact End.
Qed.

Lemma key_band_headers {F}(s t:state 64 F) tx top :
decoded_key_band s tx top ->
(forall d,d=208 \/ d=216 ->gas_cell t tx d=gas_cell s tx d) ->decoded_key_band t tx top.
Proof.
intros(Fit & Bound) Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208 (or_introl eq_refl))in B;rewrite(Same 216 (or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End Qz2d41.

Module Qz2d42.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d41 Qz39f Qz398 Qz391.
Lemma relocated_decoder_keys {F}(s t:state 64 F) decoded top next fp sp P:
located_keys s decoded P ->heap_ptr_at s top ->arena_pointers t next fp sp ->ordered_arenas next fp sp ->
w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->
located_keys t decoded P /\decoded_key_band t decoded top.
Proof.
intros(L & Keys) Hp At Ord Grow Words.
pose proof L as(p & n & widths & B & Count & Len & Sum & Stored & (h & f & st & Ap & _ & Fit & Bound) & Above).
unfold heap_ptr_at in Hp;rewrite(proj1 Ap)in Hp;injection Hp as <-.
assert(Header:forall d,d<=216 ->gas_cell t decoded d=gas_cell s decoded d).
{ intros d H;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(row_field p(n2w j))=memory s(row_field p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+ eapply transport_widths;[exact Stored|intros j J;apply Width;lia].
+ split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key & Cell & K);exists key;split;[|exact K].
destruct(row_key_cell_bounds s decoded q count j L Q N J)as(h' & _ & _ & (H & _) & _ & Lo & Hi).
rewrite(proj1 Ap)in H;injection H as <-;rewrite Words by lia;exact Cell.
- apply(key_band_headers s t decoded h (entry_key_band s decoded h P (proj1 Ap) Fit (conj L Keys))).
intros d [->| ->];apply Header;lia.
Qed.
End Qz2d42.

Module Qz2d43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2.
Import Qz162 Qz29d Qzc7e Qz1c7 Qzc81 Qz2ff Qz4be Qz4bf Qzc7d Qz4c Qz4d Qz1 Qz7f Qz2a5 Qzdb Qz195 Qza6.
Import Qzc82.
Import Qz1565 Qz3ad.
Import Qz751.
Local Example transaction_environment_observer:
forallb(excluded_entry environment_mark arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem environment_allocation_arenas {F}(start e:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start environment_allocation e ->
lower<=clock e ->guest_arenas e.
Proof.
intros M B U P At Cut.
refine(paired_source_arena environment_mark start e environment_allocation lower transaction_environment_observer env_init_exclusion
eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz2d43.

Module Qz2d44.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qz220b Qz1873.
Import Qz2cf9 Qz2d22 Qz2d3f Qz2d3c Qz2cf2.
Import Qz2d40 Qz2d2f Qz2d2c Qz19a3 Qz1c7 Qz3a6 Qzc7a Qz198c Qz996 Qz189a Qz8c Qz2ce9 Qzfd7 Qz46b Qz2f4 Qz1569 Qz99b.
Import Qz2d42 Qz2d43 Qz2d3b Qz2204 Qz2d41.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1e18 Qz2d3e Qz1822 Qz184e Qz1875 Qz1823 Qz1819.
Import Qz1444.
Definition environment_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr:=
forall tx log buf,active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).

Lemma environment_receipt_gap_intro {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
environment_receipt_gap s bs pl rows n bo arr.
Proof.
intros (h & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tr & _ & Gr & _) Gap
tx' log' buf' (h' & os & fs & _ & _ & _ & _ & _ & _ & Ts' & _) top xs ys B T G.
rewrite Ts in Ts';injection Ts' as <-.
destruct(record_groups_agree s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End Qz2d44.

Module Qz2d45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Import alignment.
Import Qz1858 Qz46.
Import Qz100d Qz93e Qz5db Qz5d9 Qz5f9 Qz2f4 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466 Qz2f5 Qz1097 Qz149d Qz39b Qz3fa Qz3fc Qz6a2 Qz400 Qz17f4 Qz14f Qza4 Qz436 Qz7.
Import Qz17f5 Qz1859 Qz17e7 Qz14f7.
Import Qz185c Qz185a Qz185b Qz51 Qzdf8 Qz17e8 Qz17dc Qz17dd Qz1857.
Import Qz464 Qz248 Qz1741 Qz17de Qz17e9 Qz17f9 Qz17f8 Qz2c8 Qz191 Qz634 Qz5da Qz751.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz8c Qz161 Qz525 Qz5c9 Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz523 Qz526 Qz52b Qz183.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Import Qz5d3 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e Qz74f Qz100d Qz465 Qz101a Qz100e Qz1017 Qz46b Qz1738 Qz17f5 Qz17e9 Qz1569 Qz17f6 Qz17f7 Qzfe2 Qz3e Qz159.
Import Qz1565 Qz19b Qz17f8 Qz1741 Qz1d Qz14f7 Qz634 Qz162 Qz10c6 Qzc7e Qz17f9 Qz461.
Import Qz17fa Qz1858 Qz1859 Qz185a Qz185b Qz1853 Qz751.
Import Qz17e7 Qz173f Qz173e Qz17dd Qz17e8 Qz17dc Qzdf8.
Import extra.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz162 Qz67b Qz1869 Qz1737 Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Import Qz1736 Qz1819 Qz1885 Qz1886 Qz1883 Qzb06 Qzb38 Qz1880 Qz188d Qz2f5 Qz17dc.
Import Qz1a2 Qz188f Qz1892 Qz9d9 Qz1890 Qz17de Qz17e8 Qz5bb Qz6af Qz124a Qz46.
Import Qz186b Qz185a Qz185c Qz1859 Qz1858 Qz1899 Qz189b Qz100d Qz74a Qz101c Qz93e Qz943 Qz4c Qz18c2.

(* the al_addrs slots are older words from the al_keys binding to msg_new: the suffix stores only te+96..te+192, and its memcpy/keccak/allocator writes land above the heap at al_keys *)
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition listed_cut:=Eval vm_compute in before_mark mark_msg after_listed_rows.
Definition listed_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg listed_cut.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit ["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition pair_head(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition store_good(x:varname)(sh:shape):bool:=(negb(word_local x) || is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) || pair_head sh).
Example guest_store_good:forallb(function_good store_good)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition value_one(v:exp 64):bool:=match v with
|Var Local x=>word_local x
|Op _ _ |panLang.Const _=>true
|panLang.Load One _=>true
|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2)
|_=>false end.
Definition te_store(q:prog 64):=match q with
|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&value_one v
|_=>false end.
Example listed_checks:
forallb(piece_ok prefix_leaf(fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg listed_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || te_store q)listed_sites=true /\
forallb site_shape listed_sites=true /\
excludes_site no_mark call_clean listed_cut=true /\fw [] listed_cut=true /\output_tail_floor_check listed_cut=true /\
excludes_site no_mark clean listed_cut=true /\
forallb(excluded_entry te_store clean)(functions guestAst)=true /\
forallb(fun k=>forallb(Qz2f5.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow listed_cut)(map strlit ["keccak_st";"keccak_pad"])=true /\
keeps_local(strlit "te")listed_cut && nobind(strlit "te")listed_cut=true /\
filter memcpy_site listed_sites=[copy_site false;copy_site true] /\
first_mark mark_msg after_listed_rows=Some msg_node /\
forallb tracked_allocator_site listed_sites=true /\decls_good store_good listed_cut=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,listed_cut=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.

Lemma pair_head_vals(vs:list(panSem.v 64)):pair_head(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.

Lemma value_one_len {F}(u:state 64 F) v val:good_locals store_good u ->value_one v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[value_one]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as <-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold store_good in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One & _);destruct(one_val _ One)as(w & ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm & Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold store_good in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_ & Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(pair_head_vals vs Ph)as(w0 & w1 & rest & ->).
destruct(_ <? _)%N in E;[|discriminate E];injection E as <-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as <-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as <-;cbn;lia|discriminate E].
Qed.

Lemma te_store_shape q:te_store q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v /\w2n c<193 /\value_one v=true.
Proof.
intros T;unfold te_store in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm & Lt) & Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.

Import Qz1854.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:heap_ptr_at t h.
Hypothesis Lt:w2n h<=w2n heap_limit.
Hypothesis Layout:keccak_scratch_layout t st pad sponge_frontier.
Hypothesis Te:has_word t(strlit "te")te0.
Hypothesis Above:w2n sponge_frontier<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:good_locals store_good t.
Local Abbreviation body:=listed_cut.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).

Lemma slot_same(u v:state 64 F):memory_globals v=memory_globals u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.

Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & Root & _).
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma listed_dest_fresh q f args u y:reached body t q u ->calls_here q f args ->dest_base f args=Some y ->memb y call_names=true ->
exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n heap_limit.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & Fw & Fl & _).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h<=w2n hp<=w2n heap_limit).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body t(w2n h)(proj1 Mt)HA [] q u Fw(fun z I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.

Lemma listed_sponge q u:reached body t q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & K & _).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body t q u(proj1 Mt)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body t q u(proj1 Mt)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* the memcpy destinations into al_keys, which is the allocation at t *)
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args & B).
rewrite B in Lex.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Lex)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(mapped_preserved _ _ _ _ Run Mt)|apply bind_same|exact Lt|exact Tail].
Qed.

Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->te_store(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & Root & TeClean & _).
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(excluded_body te_store clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach te_store clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
congruence.
Qed.

Lemma slot_store_apart q:te_store q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->
w2n c<193 ->w2n te0+w2n c<dimword 64 /\
(w2n te0+w2n c+8<=w2n x \/ w2n x<w2n te0+w2n c)) ->
preserves_phrase body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Keep & _ & _ & _ & Decls).
intros Ts Apart;destruct(te_store_shape q Ts)as(c & v & -> & Lc & Vo).
destruct(Apart c v eq_refl Lc)as(Fit & Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:has_word u(strlit "te")te0)by(unfold has_word in *;rewrite Lte;exact Te).
assert(Off:fixed_offset(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))
by(cbn[fixed_offset];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(fixed_address _ _ _ u te0 Off Tu)as A.
destruct(reached_good_locals store_good guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu & _).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _ <-;exact Pu].
pose proof(value_one_len u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(stores_below _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(mapped_stores_before _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.

Lemma slot_store q:te_store q=true ->preserves_phrase body t P q.
Proof.
intros Site;apply(slot_store_apart q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.

Lemma slot_memcpy q args:List.In q listed_sites ->site_shape q=true ->calls_here q(strlit "memcpy")args ->
preserves_invocation body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Copies & _).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site listed_sites))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high & ->).
assert(Ea:args=Qz17fa.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(writer_returns u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
destruct(listed_copy_cursor u high At)as(keys & k & Keys & K & Room).
pose proof(proj1(writer_site_shape _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some y)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(memcpy_keep u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room Av D0 N2)as(Base & Room' & Fit);
split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.

Lemma slot_keccak q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(writer_returns u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p & Ly & Lo & Hi).
pose proof(listed_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n sponge_frontier)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u y a1 a2 p vs o Ly Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.

Theorem listed_slot_spine:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
spine_ok body t P mark_msg body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check & Only & Shapes & _ & _ & Fl & _ & _ & _ & _ & _ & _ & Tracked & _).
apply(spine_check_sound body t P slot_same prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mt)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tr:tracked_observer q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
cbn[tracked_allocator_site]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(observed_output_floor tracked_observer body t u q(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|lia]) Rloc Tr)as(hu & Hu & Low & High).
destruct(allocator_effect u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof Shapes as Shq;apply List.forallb_forall with(x:=q) in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem listed_slot_frame_at a:
(forall q,List.In q listed_sites ->te_store q=true ->preserves_phrase body t P q) ->
caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(listed_slot_spine Stores)as Ok.
apply(cut_path_preserves_head body t P mark_msg
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ t Path (reached_root _ _) Ok);reflexivity.
Qed.
Theorem listed_slot_frame a:caller_path mark_msg msg_node a after_listed_rows t ->memory a x=memory t x.
Proof. apply listed_slot_frame_at;intros q _;apply slot_store. Qed.
End Slots.
End Qz2d45.

Module Qz2d46.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz29f Qz2.
Import Qz38c Qz194 Qz4c Qzdb Qz1a4 Qz2a0 Qz131 Qz63 Qz3d Qz12 Qz1c8.
Definition copy_count:prog 64:=Store(increment (strlit "te")(n2w 152))(tx_field 280).
Definition copy_array:prog 64:=Store(increment (strlit "te")(n2w 144))(tx_field 272).
Definition enable_copy:exp 64:=Cmp asm.NotEqual (Var Local(strlit "issc"))(Const(n2w 0)).
Definition install_auth:=If enable_copy (Seq copy_array copy_count) Skip.
Definition after_install:=match find_binding(strlit "issc") tx_body with Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.




Local Opaque guest_table evaluate after_install.
Lemma setcode_tag {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->
exists tag,eval s (tx_field 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4) then n2w 1 else n2w 0).
Proof.
intro E;
change(evaluate(Seq(If(Cmp asm.Equal(tx_field 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1))) Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body eval] in E.
fold(eval s (tx_field 0)) in E;destruct(eval s (tx_field 0)) as [[[tag]| |]|] eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn [asm.word_cmp ValWord] in E;destruct(decide(tag=n2w 4)) as [->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s)) with (evaluate(panLang.Return(Const(n2w 1)),s)) in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false) by (destruct(bool_decide(tag=n2w 4)) eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;rewrite (evaluate_eqn (panLang.Return _)) in E;injection E as <- _;reflexivity.
Qed.

Import Qz1b Qzd7.
End Qz2d46.

Module Qz2d47.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import alist.
Import Qz2d46 Qz38c Qzdb Qz51 Qz1b Qz107c Qz3a1.

Lemma creation_setcode_test {F}(s t:state 64 F) tx pc ls rt v:
code s=guest_table ->has_word s(strlit "tx")tx ->gas_cell s tx 0<>panSem.Word(n2w 4) ->
Qz7e.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff (vs & Args & L & _) Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(function_body guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(T:has_word en(strlit "tx")tx)by(unfold has_word,en;cbn [set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setcode_tag en t v Run)as(tag & Read & ->).
assert(Tag:gas_cell s tx 0=panSem.Word tag)by(exact(table_field_read en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(read_only_sound (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_tx_is_setcode) eq_refl en t _ C Run)).
Qed.
End Qz2d47.

Module Qz2d48.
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
Import Qz1 Qz2d45 Qz2d46 Qz2d47 Qz1247 Qz248 Qz1a2 Qz1738 Qz100d Qz100e Qz17dc Qz191 Qz17 Qz1a3 Qz7e Qz19d Qzdb Qz5 Qz19f Qz1853.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition auth_cut_tail:=before_mark mark_msg after_install.
Definition listed_auth_test:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")]
(Seq install_auth auth_cut_tail).
Definition count_write(q:prog 64):bool:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with Some n=>n=?152|None=>false end
|_=>false end.
Example listed_guard_sites:
binding_before_sites(binding_name "issc")count_write listed_cut=Some listed_auth_test /\
forallb(fun q=>negb(count_write q))(subs auth_cut_tail)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem creation_copy_unreachable {F}(t:state 64 F):
mapped t ->
(forall s,caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
exists tx,has_word s(strlit "tx")tx /\gas_cell s tx 0<>panSem.Word(n2w 4)) ->
forall u,~reached listed_cut t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach listed_cut t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find & NoLater).
destruct(binding_before_sites_sound _ _ _ _ t u _ Find Lex eq_refl)as(s & Path & Tail).
destruct(NonType s Path)as(tx & Name & Diff).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(Bad & _)|(pc & ls & rt & val & z & Ent & Run & _ & Way)];[discriminate Bad|].
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ Path))as C.
destruct(creation_setcode_test s z tx pc ls rt val C Name Diff Ent Run)as(-> & _).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad & _)|[Inside|(last & _ & Later)]];[discriminate Bad| |].
- destruct(lreach_if _ _ _ _ _ _ Inside)as[(Bad & _)|(w & Guard & Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold enable_copy in Guard;cbn [eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip (set_var (strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z)) copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End Qz2d48.

Module Qz2d49.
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
Import Qz1 Qz2d45 Qz2d46 Qz191 Qz436 Qz400 Qz17 Qz162 Qz4b Qz46 Qz74a Qz1853 Qz943 Qzdb Qz7e Qz19d Qz5 Qz19f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition count_neighbor q:=match q with
|panLang.Store dst _=>match fixed_offset(strlit "te")dst with
|Some off=> (off+8<=?152) || (152<?off)|None=>true end
|_=>true end.
Example listed_count_writers:filter(fun q=>te_store q && negb(count_neighbor q))listed_sites=[copy_count].
Proof. vm_compute;reflexivity. Qed.

Theorem listed_authorization_count {F}(t a:state 64 F)h te st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
has_word t(strlit "te")te ->w2n sponge_frontier<=w2n te ->w2n te+200<=w2n h ->
good_locals store_good t ->(forall u,~reached listed_cut t copy_count u) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=gas_cell t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply frame_slot_offset;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(listed_slot_frame_at t h st pad x M H Lim Layout ltac:(lia) ltac:(lia) a);[|exact Path].
intros q InQ Site;destruct(count_neighbor q)eqn:Other.
- apply(slot_store_apart t te x M Te Good q Site);intros c v -> Size.
cbn[count_neighbor fixed_offset]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];
pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>te_store q && negb(count_neighbor q))listed_sites)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _ (No u At)).
Qed.
End Qz2d49.

Module Qz2d4a.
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
Import Qz1741 Qz1820 Qz461 Qz436 Qz400 Qz162 Qz4b Qz46 Qz943 Qzb38 Qz1 Qz2d45 Qz2d46 Qz2d47 Qz1247 Qz248 Qz1a2 Qz1738 Qz100d Qz100e Qz17dc Qz191 Qz17 Qz1a3 Qz7e Qz19d Qzdb Qz5 Qz19f Qz1853.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2d48 Qz2d49 Qz74a.
Lemma earlier_spine_ok {F} root(start:state 64 F) P early late p q:
first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;
lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;
lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:
first_before(binding_name "issc")mark_msg listed_cut=Some listed_auth_test /\
spine_slot(binding_name "issc")(strlit "tx")listed_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem listed_creation_tag {F}(t s:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
caller_path(binding_name "issc")listed_auth_test s listed_cut t ->
has_word s(strlit "tx")tx /\gas_cell s tx 0=gas_cell t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find & Slots).
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slots);exact Tx|].
unfold gas_cell;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok listed_cut t P mark_msg listed_cut).
{ apply(listed_slot_spine t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(slot_store_apart t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(path_preserves listed_cut t P ltac:(intros u v Eq Pu;unfold P in *;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)
_ _ _ _ _ Path (reached_root _ _)(earlier_spine_ok _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem creation_count_at_message {F}(t a:state 64 F) h te tx st pad:
mapped t ->heap_ptr_at t h ->w2n h<=w2n heap_limit ->keccak_scratch_layout t st pad sponge_frontier ->
good_locals store_good t ->has_word t(strlit "te")te ->has_word t(strlit "tx")tx ->
w2n sponge_frontier<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->
gas_cell t tx 0<>panSem.Word(n2w 4) ->gas_cell t te 152=panSem.Word(n2w 0) ->
caller_path mark_msg msg_node a after_listed_rows t ->gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(gas_cell t te 152);[apply(listed_authorization_count t a h te st pad M H Lim Lay Te ltac:(lia) Room Good);[|exact Path]|exact Zero].
apply(creation_copy_unreachable t M);intros s Way.
destruct(listed_creation_tag t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name & Same).
exists tx;rewrite Same;auto.
Qed.
End Qz2d4a.

Module Qz2d4b.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Qz1890 Qz1242 Qzee4 Qz18c2 Qz943 Qz4d Qz2207 Qz751 Qz1a2 Qz2209 Qz750 Qz1dd4 Qz2c8 Qz21f5 Qz659 Qz9de Qz2f5 Qz51.
Definition stored_words(e:exp 64):option N:=
match vsize [] e with Some n=>Some n | None=>value_bound e end.
Lemma stored_words_bound {F}(s:state 64 F)e v n:good_locals size_good s ->
stored_words e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold stored_words in Bound;destruct(vsize [] e)eqn:Static.
- injection Bound as <-;rewrite(vsize_sound [] s e v n0 ltac:(intros x sh Bad;discriminate Bad) E Static);lia.
- rewrite Qzee4.LENGTH_length;exact(value_bound_length s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64)
:option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match record_store_offset key put with Some(off,e)=>
match stored_words e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None
|None=>None end|None=>None end|_=>None end end.
Theorem bounded_record_prefix_frame {F} n key limit mark p tail:
bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->good_locals size_good s ->has_word s key base ->
w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn [bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(stored_words rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn [before_mark]in Run;rewrite Off in Run;destruct(seq_done _ _ _ _ Run)as(mid & Put & Rest).
pose proof(record_store_offset_sound _ _ _ _ Id)as ->.
destruct(store_value _ _ _ _ Put)as(v & Val).
pose proof(stored_words_bound s rhs v count Good Width Val)as Len.
destruct(store_region s mid _ rhs (base+w)%w v M (increment_eval s _ _ w K) Val Put)as(G & W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as L.
assert(Km:has_word mid key base)by(unfold has_word;rewrite L;exact K).
assert(Gm:good_locals size_good mid)by(unfold good_locals;rewrite L;exact Good).
destruct(IH _ Found mid cut base a (mapped_preserved _ _ _ _ Put M) Gm Km High Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:
bounded_record_prefix 6(strlit "te")152 array_mark environment_tail=Some access_count_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_count_at_address_array {F}(s u:state 64 F)te:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->w2n te+152<dimword 64 ->
caller_path array_mark address_array_allocation u environment_tail s ->
memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply frame_slot_offset;lia).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Run & Same).
destruct(bounded_record_prefix_frame _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia) Run)
as(mid & Visit & Tail & _ & _ & Words).
destruct array_cut_shapes as(_ & _ & _ & Find & _ & _ & Mark).
destruct(normal_cut_prefix _ _ _ _ Find mid cut Tail)as(at_array & last & Way & Rem & Mem & _).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as <-.
assert(C:code mid=guest_table)by(exact(path_code _ _ (proj1 M) _ _ Visit)).
destruct environment_count_cut as(_ & _ & Check).
assert(No:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C (returning_tree_sound _ _ mid a C No 8) Way (reached_root _ _) Check)as Word.
change(memory u a=memory s a);rewrite <-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qz1855 Qz74a Qz4be Qz2ff Qz17dc Qz162 Qz4b.
Theorem environment_count_after_addresses {F}(s u t:state 64 F)te array n:
mapped s ->good_locals size_good s ->has_word s(strlit "te")te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_tail s ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit (q & b & [= <-] & Edge & Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply frame_slot_offset;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))).
rewrite(mapped_address_builder b t array (te+n2w 152)%w Mb Arr ltac:(lia) Build),Mem.
exact(environment_count_at_address_array s u te M Good Te ltac:(pose proof(w2n_lt array);lia) Path).
Qed.
Import Qz9c5 Qzdb.
Example environment_allocation_sizes:decls_good size_good environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_count_after_addresses {F}(e u t:state 64 F)te array n:
mapped e ->good_locals size_good e ->heap_ptr_at e te ->aligned 3 te ->
w2n te+200<=w2n array ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
gas_cell t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & val & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(fresh_environment_authorizations (set_locals ls(dec_clock e)) z te val(proj1 M)Hp Al
ltac:(pose proof(w2n_lt array);lia) Run)as(-> & Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in * end.
rewrite <-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as At.
pose proof(proj1(reached_good_locals size_good guest_sizes_good _ _ _ _ (proj1 M) environment_allocation_sizes Good At))as Gb.
assert(Tb:has_word b(strlit "te")te)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold gas_cell;rewrite(environment_count_after_addresses b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End Qz2d4b.

Module Qz2d4c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz746 Qz399 Qz391 Qz39f Qz305.
Local Opaque evaluate guest_table.
Lemma counted_address_row {F}(s t:state 64 F) tx records array tab n j total width tail:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nkeys")(n2w total) ->decoded_address_inputs s tx records array tab n ->
bounded_address_array s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->
stored_widths(memory s)records j(width::tail) ->
(forall i,j<=i<j+1+list.LENGTH tail ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(address_row_body,s)=(None,t) ->
has_word t(strlit "nkeys")(n2w(total+width)) /\stored_widths(memory t)records(j+1)tail.
Proof.
intros T A I Count Rows Old J Room [(wordwidth & WordCell & <-) Widths] Region Run.
rewrite address_row_code in Run;destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & Sum & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }

assert(WidthCell:memory u(indexed_word records(n2w j)24+n2w 16)%w=panSem.Word wordwidth).
{ unfold indexed_word;rewrite <-WORD_ADD_ASSOC;change(memory u(row_field records(n2w j))=panSem.Word wordwidth);rewrite Below by(apply Region;lia);exact WordCell. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
assert(Acc:has_word u(strlit "acc")(indexed_word records(n2w j)24)) by(unfold has_word;rewrite Lu;exact Re).
assert(Nu:has_word u(strlit "nkeys")(n2w total)) by(unfold has_word;rewrite Lu;apply bind_other;[discriminate|exact Count]).
destruct(addition_inputs _ _ _ _ Sum) as(p & q & Left & Right & ->).
change(FLOOKUP(locals u)(strlit "nkeys")=Some(ValWord p)) in Left;rewrite Nu in Left;injection Left as <-.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 16) Acc) Right) as Observed;rewrite WidthCell in Observed;injection Observed as <-.
split.
- unfold has_word;rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite <-word_add_n2w,n2w_w2n;reflexivity.
- apply(transport_widths(memory s));[exact Widths|intros i B;apply Below,Region;lia].
Qed.
End Qz2d4c.

Module Qz2d4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz3e.
Import Qz746 Qz2d4c Qz399 Qz391.
Local Opaque evaluate guest_table.
Theorem counted_address_loop {F} tx records array tab n:forall ws j total(s t:state 64 F),
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->has_word s(strlit "nkeys")(n2w total) ->
j+list.LENGTH ws=n ->w2n array+(n+1)*8<=w2n tab ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array(j+1) ->
stored_widths(memory s)records j ws ->(forall i,j<=i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
evaluate(listed_address_loop,s)=(None,t) ->has_word t(strlit "nkeys")(n2w(total+slots ws)).
Proof.
induction ws as[|width tail IH];intros j total s t T A I Nl Count Len Room Rows Old Widths Region Run;
assert(J:j<=n) by lia;
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab);
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia);
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia);
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run;
[assert(Nj:j=n) by(cbn [list.LENGTH] in Len;lia);rewrite Nj,N.ltb_irrefl in Run;cbn in Run;injection Run as <-;cbn [slots fold_right];rewrite N.add_0_r;exact Count|].
cbn [list.LENGTH] in Len;assert(Lt:j<n) by lia;rewrite(proj2(N.ltb_lt _ _) Lt) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(counted_address_row (dec_clock s) u tx records array tab n j total width tail T A I Count Rows Old Lt Room Widths ltac:(intros;apply Region;lia) Row) as(Nk & Wr).
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).

replace(total+slots(width::tail)) with((total+width)+slots tail) by(unfold slots;cbn [fold_right];lia).
apply(IH (j+1)(total+width) u t Tu Au Iu Nu Nk ltac:(lia) Room Ru);[replace(j+1+1) with(j+2) by lia;exact Bu|exact Wr|intros i B;apply Region;lia|exact Run].
Qed.
End Qz2d4d.

Module Qz2d4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz746 Qz4be Qz7e Qz159.
Import Qz74a Qz2d4d Qz399 Qz391 Qz39f.
Theorem count_before_key_allocation {F}(s t:state 64 F) tx records array tab n be key ws:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->decoded_address_inputs s tx records array tab n ->
list.LENGTH ws=n ->stored_widths(memory s)records 0 ws ->
(forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->has_word t(strlit "nkeys")(n2w(slots ws)).
Proof.
intros T A Nl Be Cell Low Room Rows Len Widths Region Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
assert(Nwidth:list.LENGTH ws<=n) by lia;revert Len;inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(_ & Keep).
assert(Ru:decoded_address_inputs u tx records array tab n) by(apply(decoded_address_frame s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Wu:stored_widths(memory u)records 0 ws).
{ apply(transport_widths(memory s));[exact Widths|intros j Bound;apply Keep;intro Eq;specialize(Region j ltac:(lia));rewrite Eq in Region;lia]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;intro Len.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(counted_address_loop tx records array tab n ws 0 0 st last);[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact T]]|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply bind_other;[discriminate|apply bind_same]|exact Len|exact Room|exact Ru|exact First|exact Wu|intros;apply Region;lia|exact E] end.
Qed.

Import Qz750 Qzc8d Qz5f Qz4b Qz162.
Theorem reservation_key_count {F}(s t:state 64 F) tx records array n be key:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "tx")tx ->has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
decoded_address_inputs s tx records array array n ->
(n=0 \/(located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n))) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source (q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=92274688 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(row_field records(n2w i))+8<=w2n array).
{ destruct Source as[->|[(p & count & ws & P & Q & Len & Bound & Stored & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) Slot]].
- exists [];split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|intros;lia]]].
- unfold gas_cell in P;rewrite(proj1 Rows) in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(address_array_reserved s u array n C Hp Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
apply(count_before_key_allocation u t tx records array (heap_next array(n2w((n+1)*8))) n be key ws);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold decoded_address_inputs in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I) as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End Qz2d4e.

Module Qz2d4f.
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
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305.
Import Qz74e.
Import Qz74f Qz58.
Import Qz745 Qz750.
Import Qz746 Qz73c.
Import Qz21fd.
Lemma empty_key_count {F}(s t:state 64 F):
has_word s(strlit "nal")(n2w 0) ->follows_route address_copy_path address_output_builder s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros Nl Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst;match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _=>cbn [eval] in E;injection E as <- end.
inversion Loop;subst;lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last)|-_=>assert(N:has_word st(strlit "nal")(n2w 0)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]);rewrite(no_list_iterations st last (bind_same _ _ _) N E);apply bind_other;[discriminate|apply bind_same] end.
Qed.
Lemma empty_reservation_count {F}(s t:state 64 F) array:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->has_word s(strlit "nal")(n2w 0) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
has_word t(strlit "nkeys")(n2w 0).
Proof.
intros C Hp Fit Nl (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array 0 C Hp Fit Nl eq_refl Edge) as(_ & _ & _ & _ & _ & Lu).
apply(empty_key_count u t);[unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Nl|exact Path].
Qed.
End Qz2d4f.

Module Qz2d50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz751 Qz17dd Qz1853 Qz17e9 Qz19d Qz17e8 Qz17f8 Qz2c8 Qz31f Qz17de Qz1741 Qz1857 Qz461 Qz464 Qz191 Qz1569 Qz17dc Qz17f9 Qzdf8 Qz1425 Qz248.
Import alignment.
Import Qz1858 Qz46.
Import Qz100d Qz93e Qz5db Qz5d9 Qz5f9 Qz2f4 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466 Qz2f5 Qz1097 Qz149d Qz39b Qz3fa Qz3fc Qz6a2 Qz400 Qz17f4 Qz14f Qza4 Qz436 Qz7.
Import Qz17f5 Qz1859 Qz17e7 Qz14f7.
Import Qz185c Qz185a Qz185b Qz51 Qzdf8 Qz17e8 Qz17dc Qz17dd Qz1857.
Import Qz464 Qz248 Qz1741 Qz17de Qz17e9 Qz17f9 Qz17f8 Qz2c8 Qz191 Qz634 Qz5da Qz751.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz8c Qz161 Qz525 Qz5c9 Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz523 Qz526 Qz52b Qz183.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Import Qz5d3 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e Qz74f Qz100d Qz465 Qz101a Qz100e Qz1017 Qz46b Qz1738 Qz17f5 Qz17e9 Qz1569 Qz17f6 Qz17f7 Qzfe2 Qz3e Qz159.
Import Qz1565 Qz19b Qz17f8 Qz1741 Qz1d Qz14f7 Qz634 Qz162 Qz10c6 Qzc7e Qz17f9 Qz461.
Import Qz17fa Qz1858 Qz1859 Qz185a Qz185b Qz1853 Qz751.
Import Qz17e7 Qz173f Qz173e Qz17dd Qz17e8 Qz17dc Qzdf8.
Import extra.
Import Qz1d Qz7e Qz431 Qz17 Qz5e2 Qz43a Qz432 Qz16cd Qz1012 Qz16ce Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz31f Qz5db Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz1867 Qz1866 Qz162 Qz1869 Qz1737 Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz191 Qz248 Qz159 Qz185d Qz60f.
Import Qz1736 Qz1819 Qz1885 Qz1886 Qz1883 Qzb06 Qz1880 Qz188d Qz17dc.
Import Qz1892 Qz9d9 Qz1890 Qz17de Qz17e8 Qz5bb Qz6af.
Import Qz186b Qz185a Qz185c Qz1859 Qz1858 Qz189b Qz100d Qz101c Qz93e Qz4c Qz18c2.

Import Qz2d4e Qz2d4f Qz2d45 Qz2209 Qz2208 Qz220a Qz2200 Qz73c Qz73b Qz21ff Qz21fe Qz185e Qz5dd Qz5d6 Qz316 Qz31a Qz5dc Qz2f5 Qz750 Qz74a Qz751 Qz4be Qz1820 Qzb38 Qz2f4 Qz5da Qz943 Qz1a2 Qz1853 Qz3d Qz1899 Qz188f Qz62f Qz124a Qz78e Qz67b Qz1877 Qz1818 Qz441 Qz43c Qz5ef Qz5f2 Qz434 Qz869 Qz2204 Qzc8d Qz3a1 Qz5f Qzdb Qz46.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true
|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&
match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:
first_before array_mark mark_msg environment_allocation=Some address_array_allocation /\
first_before(binding_name "al_keys")mark_msg address_array_allocation=Some after_listed_rows /\
route_marks_off(binding_tail::address_copy_path)(binding_name "al_keys")address_array_allocation=true /\
spine_slot mark_msg(strlit "al_addrs")after_listed_rows=true /\spine_slot mark_msg(strlit "nal")after_listed_rows=true /\
spine_slot(binding_name "al_keys")(strlit "te")address_array_allocation=true /\
check_marks [] after_listed_rows=true /\writes_other_heap after_listed_rows=true /\
excludes_site mem_init_mark after_fork_routine after_listed_rows=true /\
forallb(excluded_entry(binding_name "m")Qz5da.writer_family)(functions guestAst)=true /\
binding_name "m" msg_node=true /\
keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true /\
decls_good store_good Qz1d.entry_call=true /\
spine_slot mark_msg(strlit "nkeys")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma after_dec_path {F} mark target(u s:state 64 F) k sh e b:mark(Dec k sh e b)=false ->
caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

Lemma caller_route {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->
caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[-> Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm & Kd) & Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as <-.
+ destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(mid & E & P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(after_dec_path _ _ _ _ _ _ _ _ Nm Path)as(v & Ev & Sh & P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+ destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & _ & _ & Edge & P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.

Definition array_alloc_mark(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:
forallb(excluded_entry array_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem array_allocation_heap {F}(start u:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start address_array_allocation u ->
lower<=clock u ->heap_ptr_at u hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C & I).
assert(A:guest_arenas u).
{ refine(paired_source_arena array_alloc_mark start u address_array_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.

Lemma warm_binding_locals {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(reached_address_table a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route (List.repeat seq_second 7)msg_cont bound aa_node sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a msg_cont bound)in Binds.
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~Qz7e.entry_call a(strlit "msg_new")[]msg_cont ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(constructor_tail_effect a bound (strlit "m")(strlit "msg_new")[]msg_cont mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_stores_keep_older_cells 7 (strlit "m")176(fun _=>false) msg_cont aa_node message_stores_checked b sn mv Tail Mb
ltac:(apply bind_same) ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold heap_ptr_at in Htab;rewrite Gsn in Htab;change(heap_ptr_at z tab)in Htab.
unfold heap_ptr_at in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(heap_next_ge mv (n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(heap_ptr_at z top)in Top;unfold heap_ptr_at in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~Qz7e.entry_call sn(strlit "htab_new")(constructor_operands 20 32)aa_cont ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(constructor_tail_effect sn s1 (strlit "aa")(strlit "htab_new")(constructor_operands 20 32)aa_cont tab Ms ltac:(unfold heap_ptr_at;rewrite Gsn;exact Htab) Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split;[intros k Ka Km;rewrite E2,set_var_key by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite set_var_key by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.

Example loop_keeps:
Qz93e.keeps_local(strlit "al_addrs")listed_address_loop=true /\Qz93e.keeps_local(strlit "nal")listed_address_loop=true /\
forallb(Qz2f5.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* the al_keys binding state: heap at the end of the address array, al_addrs and nal unchanged *)
Lemma listed_entry_state {F}(u t:state 64 F) array n:
code u=guest_table ->heap_ptr_at u array ->w2n array<=w2n heap_limit ->has_word u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
follows_route(binding_tail::address_copy_path)address_array_allocation u after_listed_rows t ->
heap_ptr_at t(heap_next array(n2w((n+1)*8))) /\has_word t(strlit "al_addrs")array /\has_word t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(heap_next array(n2w((n+1)*8))) /\w2n(heap_next array(n2w((n+1)*8)))<=w2n heap_limit.
Proof.
intros C H Fit Nl Small(q & u1 & [= <-] & Edge & Path).
destruct(address_array_reserved u u1 array n C H Fit Nl Small Edge)as(A & Room & Limit & _ & G & L).
destruct loop_keeps as(Ka & Kn & Closed).
assert(Kloop:Qz2f5.keeps_key(strlit "heap_ptr")(fun _=>false)listed_address_loop=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2 & w1 & [= <-] & E1 & q3 & w2 & [= <-] & E2 & q4 & w3 & [= <-] & E3 & q5 & w4 & [= <-] & E4 & _ & ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[first_address_store]=>
destruct(store_keeps_bindings _ _ _ _ S)as(L1 & G1) end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root address_array_allocation u)Edge)E1)E2)E3)as Rst.
pose proof(path_code _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(listed_address_loop,?st)=(None,?fin)|- _=>
pose proof(run_keeps_key(strlit "heap_ptr")(fun _=>false)Closed(listed_address_loop,st)Cst Kloop _ _ R)as Kh;
pose proof(keeps_local_sound(strlit "al_addrs")(listed_address_loop,st)Ka _ _ R(or_introl eq_refl))as La;
pose proof(keeps_local_sound(strlit "nal")(listed_address_loop,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold heap_ptr_at;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(heap_next array(n2w((n+1)*8)))));
rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite La,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold has_word;rewrite Ln,!set_var_key by(unfold warm_index;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.


Lemma slot_offset(array:word 64) j:w2n array+8*j+8<dimword 64 ->w2n(indexed_word array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset;lia. Qed.

(* what the reached address-array allocation must supply: the count, the beneficiary key (above the sponge
   frontier, below the array) and, for a positive count, the decoded rows and the tx+216 count cell *)
Definition allocation_inputs {F}(u:state 64 F)(array:word 64):=exists n be key,
has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key /\
w2n key+27<=w2n array /\w2n sponge_frontier<=w2n key /\
(0<n ->exists tx records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array array n /\
gas_cell u tx 216=panSem.Word(n2w n) /\located_widths u tx).

(* warming_listed_rows at the msg_new binding, from the located decoded keys at the te_new binding *)
Theorem environment_listed_rows {F}(start e a:state 64 F) lower mv tx:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
good_locals store_good start ->
reached Qz1d.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
has_word e(strlit "tx")tx ->located_keys e tx(fun k=>w2n sponge_frontier<=w2n k) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
allocation_inputs u array) ->
warming_listed_rows a /\exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n sponge_frontier<=w2n k).
destruct lr_checks as(F1 & F2 & Off & SlA & SlN & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & SlK).
destruct output_floor_checks as(_ & Closed & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(path_code _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & ArrLo & _).
assert(Hu:heap_ptr_at u array)by exact H.
destruct(array_allocation_heap start u lower array M B U Sv Ru Tu Hu)as(Al & Lim).
destruct(Inputs u array PE Hu)as(n & be & key & Nl & Small & Be & Cell & Low & BeneK & Rows).
(* keyed rows at al_addrs *)
pose proof K as(L & _).
pose proof L as(p' & n' & ws & _ & _ & _ & _ & _ & (hp & fp & sp & Ptr & Ok & Room & Region) & _).
assert(Band:row_key_band e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(row_key_cell_bounds e tx q nn j L Bq Bn J)as(hp' & fp' & sp' & Ptr' & _ & _ & Hi).
destruct Ptr as(Hp & _);destruct Ptr' as(Hp' & _);rewrite Hp in Hp';injection Hp' as <-;exact Hi. }
assert(He:exists h,heap_ptr_at e h /\w2n hp<=w2n h /\w2n h<=w2n heap_limit).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_ & Up & _);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(environment_array_keys start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu & Ku).
set(stop:=heap_next array(n2w((n+1)*8))).
(* through the copy loop to the al_keys binding *)
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PUT & PTA).
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PUT)as Route.
destruct(listed_entry_state u t array n Cu Hu Lim Nl Small Route)as(Ht & Aat & Nat & RoomS & LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array stop n /\keyed_rows u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & _).
unfold has_word in Tx',Txu;rewrite Txu in Tx';injection Tx' as <-.
exists records;split;[exact Txu|split;[exact(decoded_inputs_mono u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208 & _ & _).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in *;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(heap_next array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:bounded_address_array t stop array(n+1) /\keyed_slots t array(n+1)P0).
{ destruct Rows' as[Z|(records & Txr & Ins & Kr)].
- exact(keyed_reserved_addresses u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(keyed_reserved_addresses u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded & Keyed).
(* te, sponge layout and local shapes at the al_keys binding *)
destruct(transaction_environment_precedes_addresses start u array M B Ru Hu)as(te0 & Teu & TeR).
assert(Tet:has_word t(strlit "te")te0)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(initialized_environment_sponge_after start e after_listed_rows t M B Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(reached_good_locals store_good guest_store_good Qz1d.entry_call start after_listed_rows t(proj1 M)Decls Gs Rt)as(Gt & _).
(* the heap at msg_new is above the array *)
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:has_word a(strlit "al_addrs")array)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:has_word a(strlit "nal")(n2w n))by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlN);exact Nat).
(* the nkeys count *)
assert(Nk:exists k,has_word t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(empty_reservation_count u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' & records & Tx' & Ins & G216 & Lw).
exact(reservation_key_count u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k & Nkt & Kb);exists k;split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
(* the listed rows *)
intros sn s1 tab Rsn Edge Htab.
destruct(warm_binding_locals a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc & Room2 & Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in *;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Bounded j J)as(SlotRoom & key0 & Mt0 & K27).
destruct(Keyed j J)as(k0 & Mk & Pk).
rewrite Mt0 in Mk;injection Mk as <-.
set(slot:=indexed_word array(n2w j)8)in *.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply slot_offset;change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in LimS;lia. }
assert(As:has_word s(strlit "al_addrs")array).
{ unfold has_word;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n sponge_frontier)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(indexed_eval s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,indexed_word;rewrite word_mul_n2w.
apply(fresh_word_domain array(j*8));[change(w2n sponge_frontier)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|
change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(listed_slot_frame t stop te0 sponge_state_address sponge_pad_address slot Mt Ht LimS Lay Tet ltac:(lia) ltac:(lia) ltac:(lia) Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End Qz2d50.

Module Qz2d51.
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
Import Qz1741 Qz1820 Qz461 Qz436 Qz400 Qz162 Qz4b Qz46 Qz943 Qzb38 Qz1 Qz2d45 Qz2d46 Qz2d47 Qz1247 Qz248 Qz1a2 Qz1738 Qz100d Qz100e Qz17dc Qz191 Qz17 Qz1a3 Qz7e Qz19d Qzdb Qz5 Qz19f Qz1853.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2d4a Qz2d4b Qz751 Qz2d50 Qz220a Qz2209 Qz1855 Qz750 Qz4be Qz21fe Qz752 Qz185e Qz78e Qz1d Qz60f Qz2ff Qz1853 Qz74a Qzee4 Qz31f Qz5dc Qz5db Qz100d Qz2f4 Qz5d9 Qz5dd Qz2200 Qz5da Qz31c Qz3 Qz319 Qz1ad Qze6d.
Example count_pointer_slots:
spine_slot array_mark(strlit "te")environment_tail=true /\
spine_slot(binding_name "al_keys")(strlit "tx")address_array_allocation=true /\
spine_slot mark_msg(strlit "te")after_listed_rows=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma environment_pointer_at_array {F}(e u:state 64 F)te:
mapped e ->heap_ptr_at e te ->
caller_path array_mark address_array_allocation u environment_allocation e ->has_word u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark address_array_allocation u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)
as(pc & ls & rt & val & z & (vs & _ & L & _) & Run & _ & Tail).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(Qze6d.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h & Name & -> & _).
change(heap_ptr_at e h)in Name;unfold heap_ptr_at in H,Name;rewrite H in Name;injection Name as <-.
unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem ordinary_environment_creation_count {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
good_locals size_good e ->good_locals store_good start ->
reached Qz1d.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
lower<=clock a ->has_word e(strlit "tx")tx ->heap_ptr_at e te ->w2n sponge_frontier<=w2n tx ->
w2n tx+8<=w2n te ->gas_cell e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1 & F2 & Off & _ & _ & SlTe & Marks & Pure & NoMem & ExM & ObsM & _ & Decls & _).
destruct(split_caller_path _ _ _ _ _ _ _ Path F1)as(u & PE & PU).
destruct(split_caller_path _ _ _ _ _ _ _ PU F2)as(t & PT & PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(caller_route _ _ _ t address_array_allocation u Off address_array_route PT)as Route.
destruct(transaction_permanent_floor start u address_array_allocation M Base eq_refl Ru)as(array & Hu & _).
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(array_allocation_heap start u lower array M Base U P Ru Tu Hu)as(_ & Limit).
destruct(Count u array PE Hu)as(n & Nal & Fit).
pose proof(environment_pointer_at_array e u te Me Hte PE)as Teu.
destruct(transaction_environment_precedes_addresses start u array M Base Ru Hu)as(te' & Te' & Room).
unfold has_word in Te';rewrite Teu in Te';injection Te' as <-.
destruct(transaction_environment_heap start e environment_allocation M Base eq_refl Re)as(h0 & H0 & _ & Limit0 & Al).
unfold heap_ptr_at in Hte;rewrite Hte in H0;injection H0 as <-.
assert(Hlim:w2n te<=w2n heap_limit)by exact Limit0.
pose proof(initialized_count_after_addresses e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(listed_entry_state u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht & _ & _ & End & EndLim).
assert(Tet:has_word t(strlit "te")te)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_ & TxS & TeS).
assert(Txt:has_word t(strlit "tx")tx).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PT TxS),(spine_slot_sound _ _ _ _ _ _ PE Qz220a.environment_tx_slot);exact Tx. }
assert(Head:gas_cell t tx 0=gas_cell e tx 0).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0).
destruct Route as(q & b & [= <-] & Edge & Build).
destruct(address_array_reserved u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr & _ & _ & Mem & _).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Mb.
rewrite(mapped_address_builder b t array tx Mb Arr ltac:(lia) Build),Mem.
exact(environment_to_array_cell start e u tx te M Re PE Hte Old Hlim). }
pose proof(initialized_environment_sponge_after start e after_listed_rows t M Base Re
(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(reached_good_locals store_good guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_ & Closed & _).
assert(NoInit:forall q st args,reached after_listed_rows t q st ->calls_here q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
set(stop:=heap_next array(n2w((n+1)*8)))in *.
assert(Ft:pointer_property(above_floor(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(runtime_heap_floor after_listed_rows t(w2n stop)(proj1 Mt)NoInit(binding_name "m")ExM Marks Pure Ft msg_node a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h & Hha & Lha & _).
unfold heap_ptr_at in Ha;rewrite Ha in Hha;injection Hha as <-;lia. }
exact(creation_count_at_message t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia) ltac:(rewrite Head;exact Tag) Zero PA).
Qed.
End Qz2d51.

Module Qz2d52.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d41 Qz39f Qz398 Qz391.
Import Qz2d42 Qz220a Qz2d3a Qz2202 Qz2203 Qz745 Qz750 Qz751 Qz21fe Qz2209 Qz752 Qz74c Qz2200 Qz2208 Qz2d43 Qz62f Qz2f4 Qz19b Qz31c Qz198c Qz1c7 Qz2d38 Qz195.
Import Qz441 Qz43c Qz159 Qz19d Qz4b.
Local Example array_arena_exclusions:
forallb(excluded_entry array_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry array_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma environment_array_heap_order {F}(start e u:state 64 F)hp array:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->heap_ptr_at u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(transaction_environment_precedes_addresses start u array M B Ru A)as(te & Named & Order).
pose proof(path_code _ _ (proj1 M) _ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(cut_binding_edge array_mark _ u e (strlit "te") One (strlit "te_new") [] environment_tail eq_refl Path)as(pc & ls & rt & rv & z & Ent & Run & Edge & Tail).
destruct Ent as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(new_transaction_environment (set_locals ls(dec_clock e))z rv Ce Run)as(ptr & G & -> & _).
change(heap_ptr_at e ptr)in G;unfold heap_ptr_at in G;rewrite H in G;injection G as <-.
assert(Keep:spine_slot array_mark(strlit "te")environment_tail=true)by(vm_compute;reflexivity).
unfold has_word in Named;rewrite(spine_slot_sound _ _ _ _ _ _ Tail Keep)in Named.
rewrite(bind_same _ _ _)in Named;injection Named as <-;exact Order.
Qed.

Lemma reached_array_ordered {F}(start u:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start address_array_allocation u ->
lower<=clock u ->guest_arenas u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A & I).
refine(paired_source_arena array_mark start u address_array_allocation lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem allocation_listed_rows {F}(start pre e u:state 64 F) lower tx ts array:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1d.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
has_word u(strlit "tx")tx /\located_keys u tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx) /\
exists n,has_word u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
(0<n ->exists records,gas_cell u tx 216=Word(n2w n) /\decoded_address_inputs u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(process_decoder_boundary_range start pre lower tx M R Cut Input Named)as(_ & Pre & Keys).
assert(Header:forall off,off<=216 ->gas_cell e tx off=gas_cell pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:located_keys e tx(fun key=>w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key & K & Span);exists key;split;[|exact Span].
destruct(row_key_cell_bounds pre tx q n j Pre Q N J)as(h & f & st & (Hh & _) & _ & Lo & Hi).
unfold heap_ptr_at in Hh;rewrite H in Hh;injection Hh as <-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re (cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(reached_array_ordered start u lower M B U P Ru Time)as(h & fp & sp & Ap & Ord).
unfold heap_ptr_at in A;rewrite(proj1 Ap)in A;injection A as <-.
pose proof Width as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
assert(Old:w2n old<=w2n heap_limit)by exact(proj1(proj2 OrdE)).
pose proof(environment_array_heap_order start e u old h M B Re Path (proj1 Ptr)(proj1 Ap))as Before.
destruct(relocated_decoder_keys e u tx old h fp sp _ Ke (proj1 Ptr) Ap Ord ltac:(lia)
(fun a _ End=>environment_to_array_cell start e u a old M Re Path (proj1 Ptr) End Old))as(Ku & _).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(reached_access_count start u (proj1 M) Ru)as[Zero|(other & n & Name & Nal & Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold has_word in Name;rewrite Tu in Name;injection Name as <-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(located_access_geometry u tx n h (proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records & Rows & Addr & Max & Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key & K & Low & High).
exists key;split;[exact K|lia].
Qed.
End Qz2d52.

Module Qz2d53.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Open Scope N_scope.
Local Opaque guestAst guest_table.



Import Qz2d41 Qz39f Qz398 Qz391.
Import Qz2d42 Qz220a Qz2d3a Qz2202 Qz2203 Qz745 Qz750 Qz751 Qz21fe Qz2209 Qz752 Qz74c Qz2200 Qz2208 Qz2d43 Qz62f Qz2f4 Qz19b Qz31c Qz198c Qz1c7 Qz2d38 Qz195.
Import Qz441 Qz43c Qz159 Qz19d Qz4b.
Import Qz2d52 Qz2d50 Qz2d45 Qz189b Qz1853 Qz15b5 Qz943 Qz2b8.

Lemma declaration_preserves_locals {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Lemma initialized_store_locals input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->good_locals store_good(set_clock k s0).
Proof.
intros D;change(gl_map store_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty.
Qed.

Definition reservation_beneficiary {F}(s:state 64 F)(array:word 64):=exists be key,
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key /\
w2n sponge_frontier<=w2n key /\w2n key+27<=w2n array.

Theorem guarded_allocation_inputs {F}(start pre e a:state 64 F) lower tx ts:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1d.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_widths e tx ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->heap_ptr_at u array ->
reservation_beneficiary u array ->allocation_inputs u array /\located_widths u tx /\has_word u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp (be & key & Be & Key & Low & High).
destruct(split_caller_path _ _ _ _ _ _ _ Path (proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(allocation_listed_rows start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)
as(Name & K & n & Nal & Size & Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.

Theorem initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body pre ->lower<=clock pre ->has_word pre(strlit "tx")tx ->heap_ptr_at pre ts ->
reached Qz1d.entry_call start environment_allocation e ->has_word e(strlit "tx")tx ->
located_keys e tx(fun key=>w2n sponge_frontier<=w2n key) ->decoded_key_band e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->reservation_beneficiary u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Inputs:forall u array,caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ou Hp;exact(proj1(guarded_allocation_inputs start pre e a lower tx ts M B U P Input
At Cut Named H Re Te (proj1 Keys) Band Words Path Time u array Ou Hp (Beneficiary u array Ou Hp))). }
destruct(environment_listed_rows start e a lower mv tx M B U P (initialized_store_locals input ctxt s0 k D)
Re Path Time Ha Limit Te Keys Inputs)as(Rows & Count);exact(conj Count Rows).
Qed.
End Qz2d53.

Module Qz2d54.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz2d3d Qz2d3c Qz19a3 Qz184e Qz996 Qz198c Qz1c7 Qz3a6 Qzc7a Qz14f7 Qzd6e.
Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.

Import Qz2d00 Qz173f.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz2d0a Qz2d09 Qz1e18.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* The fresh-record call strictly consumes clock. *)
Lemma fresh_call_strict_clock {F}(en mid:state 64 F):
evaluate(Qz996.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Positive.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & val & z & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.

(* guarded_price_layout without the current transaction's return. *)
Theorem guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End Qz2d54.

Module Qz2d55.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.

Import Qz2cf9 Qz2d22 Qz2d3f Qz2cf2.
Import Qz2d40 Qz189a Qz8c.
Import Qz2d42 Qz2d43 Qz2d3b Qz2204 Qz2d41.
Import Qz1822 Qz1875 Qz1823 Qz1819.
Import Qz1444.
Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz198c Qzc7a.
Import Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.

Import Qz2d00 Qz173f.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz2d0a Qz2d09 Qz1e18.
Import Qz2d44 Qz2d54.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

(* The guarded environment layout and band without the current transaction's return. *)
Theorem guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached Qz1d.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.

Theorem guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End Qz2d55.

Module Qz2d56.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Import Qz1847.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).


End Pipeline.
End Qz2d56.

Module Qz2d57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Import Qz1848 Qz1847.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2d57.

Module Qz2d58.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Import Qz1847.
Import Qz2d57 Qz184b Qz17f7 Qz1094 Qz1098 Qz1848.
Import Qz1849.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz2d58.

Module Qz2d59.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qzd95 Qz2c8 Qz248 Qz630.
Import Qz1740 Qz184e.
Import Qz18b8.
Import Qz19a9.






Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\block_receipt_rows s bs bo arr).

Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(gas_cell s bo 24).










End Stages.
End Qz2d59.

Module Qz2d5a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Import Qzc93 Qz7fa Qzbf2 Qz46.
Theorem decoder_preserves_input_spans {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n arr+16*n<=w2n hp ->descriptors_below_payload s arr n pl ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
descriptors_below_payload t arr n pl /\exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(decoder_prior_word s t hp fp sp rv a M Ptr Ord Low Run)as(endp & _ & _ & _ & Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p & l & P & L & R);exists p,l;unfold tx_length_cell in *;
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(decoder_prior_word s t hp fp sp rv (n2w 0) M Ptr Ord ltac:(change(8<=w2n hp);lia) Run)
as(next & P & O & Fit & _);exists next;auto.
Qed.
End Qz2d5a.

Module Qz2d5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Import Qzc93 Qz7fa Qzbf2 Qz46.
Import Qz2d5a Qz198c Qz51 Qz10 Qzc.
Lemma iterator_table_data {F}(s t:state 64 F) arr n pl:memory_globals t=memory_globals s ->
iterator_table s arr n pl ->iterator_table t arr n pl.
Proof.
intros E (Rows & hp & H & (h & fp & sp & Ptr & Ord) & Pl & Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold descriptors_below_payload in *;rewrite Mem;exact Rows|exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End Qz2d5b.

Module Qz2d5c.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qzcff Qz9b5 Qzd20 Qz1987 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Import Qzfd7 Qzce4 Qzcdb Qzce5 Qzce6 Qz516.
Import Qzc79 Qz10b9 Qz10bb Qz62f.
Import Qz99b Qz2f4 Qz5da Qz5db Qz316 Qz34b Qz431 Qz9ff.
Local Example loop_after_output:
(forallb(cut_entry alloc_output_mark installed_tx_loop before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output tx_loop=false /\
forallb(excluded_entry installed_tx_loop Qz5da.writer_family)(functions guestAst)=true /\
excludes_site installed_tx_loop Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry installed_tx_loop clear_family)(functions guestAst)=true /\excludes_site installed_tx_loop clear_family clear_output=true /\
installed_tx_loop output_init=false /\installed_tx_loop(Seq clear_output output_tail)=false /\installed_tx_loop tx_loop=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem loop_descriptor_arenas input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_loop head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo /\w2n bo+88<=w2n hp /\heap_ptr_at head hp /\guest_arenas head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start head lower loop_after_output M B U P At Cut)as(bo & out & Bo & Out & H & Path).
destruct(initialized_state_record_before_output input ctxt s0 k out bo D M Out H)as(bs & Before & Stable).
destruct(block_record_at_observer _ _ start head lower loop_after_output M B U P At Cut)as(bo' & hp & E & Hp & Gap & Limit).
rewrite Bo in E;injection E as <-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(paired_source_arena installed_tx_loop start head tx_loop lower);try eassumption;try reflexivity.
Qed.
End Qz2d5c.

Module Qz2d5d.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz60f Qz22 Qz182d Qzbf2.
Import SourceSemantics.
Import Qz1833 Qzc85 Qz4c Qzb51 Qzc6a.
Import Qz1834 Qzc82 Qz62f Qz60f Qz611 Qz440 Qz323 Qz2f7 Qzc81 Qzd49 Qz437 Qzd48.
Import Qzcd3 Qzcd1 Qz39b Qzcd2 Qz4d Qz70 Qz159.
Import Qz516 Qzcff Qz9b5 Qzd20 Qz1987 Qzce6 Qz996 Qz19d Qzc6c Qz1a3 Qz3a8.
Import Qz1988 Qz1837 Qz1989 Qzce4 Qzcdb Qzce5 Qzd4b Qzcda.
Import Qz198b Qz198c Qz198d.
Import Qz198e.
Theorem transaction_pointer_ordered_bounds input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start payload_pointer_decl t ->system_call_input_frame start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\installed_input_array start arr(w2n count)pl /\has_word t(strlit "pl")pl /\
gas_cell t pl 32=Word arr /\has_word t(strlit "ntx")count /\iterator_table t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ transaction_pointer_from_history (proj1 M) Root)as(s & Visit & Path).
destruct(initialized_history_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit Calls)as(pl & bs & n & Pl & Ntx & Front & Small & Block & Floor & Count & Rows).
destruct(after_history_transaction_spans start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' & N' & C' & R & hp & Ptr & Low & High).
pose proof R as(Room & arr & cnt & A & L & Bound & Order & Size & Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc97.block_pointer_after_init) after_history s _ t (path_code _ _ (proj1 M) _ _ Visit) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qz198e.transaction_pointer_arenas start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End Qz2d5d.

Module Qz2d5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Import Qzc93 Qz7fa Qzbf2 Qz46.
Import Qz2d5a Qz198c Qz51 Qz10 Qzc.
Import Qz2d5b.
Theorem iteration_rows_from_process {F}(start s t:state 64 F)arr n pl:
mapped start ->reached Qz1d.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
iterator_table s arr n pl ->
(forall en z ret,reached tx_iteration s tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return ret),z) ->
iterator_table en arr n pl ->descriptors_below_payload z arr n pl) ->descriptors_below_payload t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(source_work_total statement_steps tx_iteration s)as(k & Work).
destruct(completed_tx_iteration s t k (proj1 Ms) Run Work)as(d & dz & en & z & tx & ret & dc & pc & D & _ & _ & Dom & Code & Begin & Mid & End & Exec & _ & _ & Visit & _).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold descriptors_below_payload;rewrite Same;fold(descriptors_below_payload z arr n pl).
apply (Process en z ret Visit Exec), (iterator_table_data dz en _ _ _ Mid).
destruct(iterator_table_data s d arr n pl Begin Inp)as(Rows & h & Hp & (hp & fp & sp & Ptr & Ord) & Below & Fit).
unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(decoder_preserves_input_spans d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After & next & P & O & Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End Qz2d5e.

Module Qz2d5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qzf Qz46c Qzc7f Qzc79 Qzc80 Qzc87 Qz31 Qz1a3.
Import Qz198c Qz31c Qz198e Qz198b Qz2d5b Qz9ff Qz198d Qz516 Qz437 Qz60f Qz22 Qzb97.
Import SourceSemantics.
Import Qz2d5c Qz2d5d Qz2d5e Qz2f5 Qzc97 ProtectedGlobal.
Import Qz1988 Qz29d Qz46 Qz39b Qz436 Qzfd7 Qz1990 Qzd2f Qz1830.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->lower<=clock init ->system_call_input_frame start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\digit_workspace_before start pl /\input_nibble_order start pl /\installed_input_array start arr(w2n count)pl /\has_word init(strlit "ptxs")arr /\has_word init(strlit "ntx")count /\iterator_table init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ transaction_pointer_path C Visit)as(s & At & Path).
destruct(transaction_pointer_ordered_bounds input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) At Calls)as(pl & arr & count & bs & Bs & PlFit & Size & Order & Track & Pl & Cell & Num & Table).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia).
pose proof(pointer_after_digit_workspace input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(pointer_nibble_before_payload input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p & mid & [= <-] & E1 & q & last & [= <-] & E2 & _ & <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v |- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as -> end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import Qz2d29.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End Qz2d5f.

Module Qz2d60.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import extra.
Import Qzbf2 Qzb97 Qz7fa Qz3d Qz195.
Import asm.
Import lemmas.
Import Qz31c Qz2d2b Qz2d29 Qz198c Qzc7c Qz2d2c Qz2d2d Qz436.

Import Qz2d2e.

Theorem process_recipient_input_range {F}(start en:state 64 F) lower (bs tx:word 64):
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
has_word en(strlit "tx")tx ->
exists key,gas_cell en tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs) /\
forall hp,heap_ptr_at en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & _).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
destruct(dispatch_decoder_recipient_span_on_path start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)))
as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & K & Low & top & fp & sp & Ptr & Ord & Fit).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Local.
unfold has_word in Named,Local;rewrite Named in Local;injection Local as <-.
destruct(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)as(Bd & Hi).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold gas_cell in *;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold heap_ptr_at in H;rewrite G,(proj1 Ptr)in H;injection H as <-;exact Fit.
Qed.
End Qz2d60.

Module Qz2d61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import alignment.
Import Qz19a3 Qzd55 Qzd24 Qz40a Qz2d2e Qz2d2c Qz198c Qz436.
Import Qz2d2f Qz2d5f Qz2d60 Qz2d29 Qzbf2 Qz46.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1d.entry_call start lower.
Hypothesis P:saved_pair_words Qz1d.entry_call start lower.
Hypothesis Seed:forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_environment_recipient_range en (e:state 64 F) tx ts:
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
has_word en(strlit "tx")tx ->heap_ptr_at en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd & Ceiling);split;[exact Bd|].
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_ & [_ Catalog] & _).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(process_recipient_input_range start en lower bs tx M At Cut Span Named)as(key & Cell & Range & Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End Qz2d61.

Module Qz2d62.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz2a0 Qz2210 Qz21ed Qzfd7 Qz2f5 Qz516 Qz437 Qz2212 Qz19ac Qz21f4 Qz436 Qz22 Qz31c Qz99a Qzd57 Qz220e Qz17 Qz2ff Qz60f Qz7e Qz10dc Qz1a3 Qz1d Qz6b7 Qz162 Qz1a2.
Open Scope N_scope.
Import Qz5.
Local Opaque evaluate guest_table guestAst.

Import Qzc7f Qz19a8.
Theorem entry_beneficiary_geometry input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->system_environment_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qz2f5.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru (KeepBe _ _ R) Run Cv).
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc)))) bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.
End Qz2d62.

Module Qz2d63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.
Import Qzd62.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd6a Qzd63 Qzd64 Qzd66 Qz9fd Qzd6c Qz889 Qzc30 Qz6b5 Qz162 Qz9fa Qz9f7 Qz67b Qzd60 Qz972 Qz973 Qzd54 Qzd5c Qz3 Qz1 Qz7e Qzefd Qz17 Qzdb Qz6b0 Qz22 Qz2ff Qz19b Qz7f Qz4b.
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
Import Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.
Import Qzd62.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qzd6c Qz67d Qz9fc Qz67b Qz66d Qz4b.
Import alignment.
Import Qz1736 Qz19a4 Qz1dd8 Qz973 Qzd6c Qzd6a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the geometric companion: every grouped table at s avoids the block-key/output gap *)
Definition tables_avoid_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf:=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from(environment_gap bs bo)item.

(* seed at the price binding: the layout over regions extends to regions plus the gap *)
Theorem layout_add_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
ordinary_mark_layout bs pl rows count bo arr tx log buf regions s ->tables_avoid_gap s bs pl rows count bo arr tx log buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
ordinary_mark_layout bs pl rows count bo arr tx log buf(fun b n=>regions b n \/environment_gap bs bo b n)s.
Proof.
intros(Active & Ext & Apart) Gap Lo Room.
pose proof Active as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

(* the reader at an actual admission setter entry: its field table is away from the environment record *)
End Qz2d63.

Module Qz2d64.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz996 Qz198c Qz1c7 Qz3a6 Qzc7a Qz14f7 Qzd6e.
Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz248 Qz31c Qz8c Qz684 Qza01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.
Import Qzd62.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qzd6a Qzd63 Qzd64 Qzd66 Qz9fd Qzd6c Qz889 Qzc30 Qz6b5 Qz162 Qz9fa Qz9f7 Qz67b Qzd60 Qz972 Qz973 Qzd54 Qzd5c Qz3 Qz1 Qz7e Qzefd Qz17 Qzdb Qz6b0 Qz22 Qz2ff Qz19b Qz7f Qz4b.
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
Import Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.
Import Qzd62.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qzd6c Qz67d Qz9fc Qz67b Qz66d Qz4b.
Import alignment.
Import Qz1736 Qz1dd8 Qz973 Qzd6c Qzd6a.
Import Qz2d3f Qz19a9 Qz2d63 Qz19a4 Qz184e Qz184f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* the fresh-call step: block rows avoid the gap before state_fresh_tx (block_environment_rows), and
   the new transaction rows are built at or above ts, past bo *)
Theorem fresh_tables_avoid_gap {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock pre ->
reached Qz1d.entry_call start Qz996.fresh_tx_call pre ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_environment_rows pre bs bo ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
tables_avoid_gap m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold segment_apart;left;lia.
Qed.

(* guarded_price_layout with the gap added to the seeded region set: the mark layout at the price
   binding is over the receipt regions plus environment_gap, which the admission traversal carries
   to every setter entry, where layout_field_away applies *)
End Qz2d64.

Module Qz2d65.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qz29d Qz17dc Qz154e Qz1 Qz437 Qz751 Qz436 Qz22 Qz31c Qzd57 Qz191 Qz17 Qz1736 Qz188a Qz2cf9 Qz2cf2 Qz1870 Qz1819 Qz188d Qz1873 Qz1562 Qz60f Qz7e Qz50 Qz2d22 Qz1a3 Qz67b Qz220b Qz1d Qz9ec Qz1a2.
Open Scope N_scope.
Import Qz5.
Local Opaque evaluate guest_table guestAst.

Theorem price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage (reg:word 64->N->Prop):
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64) ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->contained_word b len a ->
w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))
ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;
rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))
ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))) ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qz2d65.

Module Qz2d66.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19a3 Qz2d62 Qz2d64 Qz2d65 Qz2d53 Qz19ac Qz2210 Qz19a9 Qz184d Qz19b Qz220a Qz1819 Qz2d3f Qz2d2f Qz2d44 Qz1870 Qz19a4 Qz996 Qz2ce9 Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz1e18 Qz17 Qz2ff Qz1a3 Qz22 Qz437 Qz751 Qz1820 Qz191 Qz17dc Qzfd7 Qz9ec Qzdf9 Qz67b Qz156a Qz750 Qzfdc Qz220d Qz31f Qz4b Qz162 Qz1565 Qz1a2 Qz60f Qz436 Qzd8a Qz1c7 Qz2209 Qz2d61 Qzced Qzd57 Qzd6a.
Import Qz31c Qz198c Qz220f Qz34f Qz99b Qz29d Qz46b Qz1879.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

Import Qz2d05 Qz1822 Qz9fd Qz1736 Qz1444 Qz184f.
Import List.

Lemma mark_block_rows {F}(s:state 64 F) bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
represented_rows s bs (fun xs=>forall r,List.In r xs ->apart_from reg r).
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _ (or_introl I))).
Qed.

Definition beneficiary_position {F}(s:state 64 F)(bs bo:word 64):=
forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->
let a:=(env+n2w 32)%w in w2n a+8<=w2n bo /\w2n(block_key_address bs)+64<=w2n a /\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a.
End Qz2d66.

Module Qz2d67.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.

Import Qz2cf9 Qz2d22 Qz2d3f Qz2cf2.
Import Qz2d40 Qz189a Qz8c.
Import Qz2d42 Qz2d43 Qz2d3b Qz2204 Qz2d41.
Import Qz2d44 Qz2d2e.
Import Qz2d51 Qz2d53 Qz2d50 Qz2d52 Qz2d45 Qz2209 Qzee4 Qz943 Qz1853 Qz15b5.
Import Qz1822 Qz1875 Qz1823 Qz1819.
Import Qz1444.
Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz198c Qzc7a.
Import Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.

Import Qz2d00 Qz173f.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz2d0a Qz2d09 Qz1e18.
Import Qz2d44 Qz2d54.
Import Qz2d55.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Creation tag and count at the message without the current transaction's return. *)
Theorem guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0) ->gas_cell e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_ & tx & top & FirstName & Local & _ & _ & Keep & _ & Size & _).
unfold has_word in Name,Local;rewrite Name in Local;injection Local as <-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
unfold gas_cell in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(creation_recipient_excludes_setcode start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.

Theorem guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Rm:reached Qz1d.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx & key & te & Tx & _ & Floor & Hp & Room & _)&decoded & top & Named & Te & Htop & _ & Words & Keys & Band).
unfold has_word in Te;rewrite Tx in Te;injection Te as <-.
assert(Different:gas_cell e tx 0<>panSem.Word(n2w 4)).
{ exact(guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:good_locals size_good start)by(change(gl_map size_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty).
pose proof(proj1(reached_good_locals size_good guest_sizes_good Qz1d.entry_call start environment_allocation e (proj1 M) eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(ordinary_environment_creation_count start e a lower tx te M B U P Ge (initialized_store_locals input ctxt s0 k D) Re Way Ta Tx Hp Floor ltac:(lia) Different).
intros u array Ou H;destruct(split_caller_path _ _ _ _ _ _ _ Way (proj1 lr_checks))as(u' & First & Rest).
pose proof(caller_path_deterministic _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(allocation_listed_rows start en e u lower tx top array M B U P Input At ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Named Htop Re Tx (proj1 Keys) Band Words Ou Tu H)
as(_ & _ & naddr & Naddr & Size & _);exists naddr;auto.
Qed.
End Qz2d67.

Module Qz2d68.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz751 Qz195.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz2f4 Qz1569 Qz14f7 Qz19b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz996 Qz1565 Qz1820 Qz1878 Qz173e.
Import Qz2d00 Qz2d01 Qz156a Qzced.
Import Qz2d02 Qz1740 Qz173f Qz3a5 Qz249 Qz1991 Qz1837 Qzd5e Qzce6 Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qzb38 Qz2d03.
Import Qz189a.
Import Qz2d44 Qz19a3 Qz2d2f Qz2d3b Qz198c Qzc7a Qz3a6 Qz1c7 Qz2204 Qz2d41.

Import Qz19a8 Qz2d56 Qz2d58 Qz2d57 Qz184b.
Import Qz1e18 Qz18b8 Qz2d59.
Import Qz1fea.
Import Qz2d5f Qz2d61.
Import Qz2d05 Qz184f Qz19a9 Qz2d66.
Import Qz2d06.
Definition ordinary_environment_at_message {F}(start site:state 64 F)bo arr pl rows n bs c:=
warmed_catalog_range start site bo arr pl rows n bs c(block_key_address bs) /\beneficiary_position site bs bo.
End Qz2d68.

Module Qz2d69.
Import Qz18ad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e1f Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2d00 Qz2d01.
Import Qz2d02 Qz1740 Qz173f Qz1991 Qz1837 Qzd5e Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qz2d03.
Import Qz189a.
Import Qz1823 Qz1852 Qz1fea Qz13e5 Qzd57.
Import Qz2d04 Qz184f Qz2d05.
Import Qz2d06 Qzdc9.
Import Qz2d08 Qz1fe9 Qzf0b.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qz46 Qz183 Qz9b7 Qz39b.

Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz996 Qz1a2 Qz9ff Qz60 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.

Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qz2d0a Qz2d09.
Import Qz189b Qz1817 Qz1551 Qzde7 Qzd6a Qzd62 Qz154e Qz436 Qz162 Qz630 Qz1d Qz7e Qz19b Qz3a5 Qz249 Qz1a3 Qz5f Qz31c Qz60f Qz13e7 Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.
Import Qz13e5 Qz1e1f.
Import Qz751 Qz1853 Qz189a Qz4b.
Import Qz18ad Qz1822 Qzd77 Qzd6b.
Import Qzdc9 Qzdb.
Import Qz1fe9.
Import Qz1fea Qz1852.
Import Qz2d1c Qz2d1d Qz2d1e.
Import Qz2d1f Qz1ad2.
Import Qz173e Qz14f7 Qzd5c.
Import words.
Import asm.
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Import Qz19aa Qzc7f Qzc79 Qz9ff Qz6e2 Qzf Qz31c Qz2f5.
Import Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz248 Qz46b Qz2775 Qz181c Qz181b Qz2c8 Qz249 Qz31f.
Import Qz173f Qz1565 Qz996 Qz19b Qz191 Qz4da Qz1a2.

Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz60f Qz17fb Qz184e Qz1740 Qz173e Qz184f Qz173d Qz14f7.
Import Qz2d20 Qz2d21 Qz2776 Qz19a3 Qz2d0a.
Open Scope N_scope.

(* Shared producer at an arbitrary reached invoke_message site: the warming catalog (protected=bo), the journal bound
   and the warm links, all for the guard's (bo,arr). *)
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(guarded_journal_bound_at en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End Qz2d69.

Module Qz2d6a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.

Import Qz2cf9 Qz2d22 Qz2d3f Qz2cf2.
Import Qz2d40 Qz189a Qz8c.
Import Qz2d42 Qz2d43 Qz2d3b Qz2204 Qz2d41.
Import Qz2d44 Qz2d2e.
Import Qz2d51 Qz2d53 Qz2d50 Qz2d52 Qz2d45 Qz2209 Qzee4 Qz943 Qz1853 Qz15b5.
Import Qz1822 Qz1875 Qz1823 Qz1819.
Import Qz1444.
Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz198c Qzc7a.
Import Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878 Qz173f.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.


Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz2d0a Qz2d09.


Import Qz2d00 Qz2d01 Qz156a Qzced.
Import Qz2d02 Qz1740 Qz173f Qz3a5 Qz249 Qz1991 Qz1837 Qzd5e Qzce6 Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qzb38 Qz2d03.
Import Qz189a.
Import Qz2d44 Qz19a3 Qz2d2f Qz2d3b Qz198c Qzc7a Qz3a6 Qz1c7 Qz2204 Qz2d41.
Import Qz19a8 Qz2d56 Qz2d58 Qz2d57 Qz184b.
Import Qz1e18 Qz18b8 Qz2d59.
Import Qz1fea.
Import Qz2d5f Qz2d61.
Import Qz2d05 Qz184f Qz19a9 Qz2d66.
Import Qz2d06.
Import Qz2d67 Qz2d55 Qz2d68 Qz2d54.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* The environment seeds at every environment allocation of a guarded transaction, without its return. *)
Theorem guarded_environment_seeds input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall en m e,reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
environment_receipt_gap e bs pl rows n bo arr /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)
by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(guarded_environment_recipient_range start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts
(fun iter Time0 At0=>Spans iter ltac:(lia) At0) At Earlier Name H Keep)as(key & Cell & Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End Qz2d6a.

Module Qz2d6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Theorem timed_beacon_witness_catalog input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Cut U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs ws (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia) Before)(conj Buffer KeyReg)))).
Qed.
End Qz2d6b.

Module Qz2d6c.
Import Qz50.
Import Qz248.
Import Qz191.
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
Import Parameters SourceSemantics.
Import Qz516 Qz19a6 Qz220c Qz1876 Qz511 Qz2f5 Qzc7f Qz10dc Qz1c7 Qz4be Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qzfd7 Qz1a3 Qz51 Qz19b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzce4 Qzce6 Qzce5 Qz1877 Qz19d Qz52.
Definition history_tail_effect(p:prog 64):=before_loop_effect p &&negb(early_system p).
Fixpoint history_tail_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>history_tail_check q
|Seq a b=>(read_only no_reads a ||history_tail_effect a) && history_tail_check b
|_=>false end.
Example history_tail_checked:history_tail_check after_history=true.
Proof. vm_compute;reflexivity. Qed.
Lemma history_tail_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem before_loop_system_returns input ctxt s0 k initial lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached Qz1d.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
evaluate(beacon_call,b)=(None,bret) /\reached first_system_site b history_call_site h /\
state_frame h=state_frame bret /\clock h<=clock bret /\evaluate(history_call,h)=(None,hret) /\clock initial<=clock hret /\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration block_tx_spine _ initial bret (strlit "lasth") One history_hash_init (Seq choose_history_hash history_call_site) eq_refl Next)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run; eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(read_only_observation (fun x:state 64 HostMemory.HostMemory=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ (proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret) h None (eq_trans(evaluate_code_invariant _ _ _ _ Beacon) C) Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(history_tail_effects _ b initial _ _ _ (fun s=>memory s addr=memory hret addr) Same _ Tail history_tail_checked (path_code _ _ C _ _ Rt) Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
+ eapply block_fresh_preserves_record;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+ exact(history_ancestor_preserves_block input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia) Name Small Step).
Qed.
End Qz2d6c.

Module Qz2d6d.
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
Import Qzec9 Qz947 Qz2c4 Qz2f0 Qz437 Qz34e Qz2a3 Qz1c6 Qz1c5.
Import Qz13be Qz1100 Qzf Qzf43 Qz703.
Import Qz13d3 Qz121a Qz1965 Qz1b1c Qz1219 Qzef9 Qz62f Qz5f Qz13b3 Qz6d1 Qz13c1 Qz73e Qz390 Qz469 Qzedb Qz2e4 Qzeab Qz46c Qz4d.
Import Qz1b1d Qzc Qz10 Qzd8c Qzed0 Qz2f1 Qz51 Qzd8e Qz8c Qz490.
Import Qz467 Qz466 Qz45f Qz464 Qz52 Qz31c Qz461 Qz1919.
Import Qz1f5b.
Import Qz1.
Import Qz1c4a Qz2b9 Qzeed Qz4c Qz46 Qz45b Qz2b2 Qzd8a Qz100d Qz946 Qz1a3 Qz968 Qz940 Qz150.
Import Qz1c4b Qz1b80 Qz16ba Qz4b3 Qz2f5 Qz352 Qz2b7 Qz1247.
Import Qz1b24 Qz46a Qz1a2 Qz1c49 Qz1ec8.
Import Qz2da.
Import Qzf53.
Import Qzdb Qz3 Qz2cb Qze5 Qz7f Qz1b89 Qz60f Qz2ee Qz1c48 Qz1ecd Qz19d Qz7e Qz50 Qz322 Qz350 Qz5 Qz1d Qz13b2 Qz949 Qz468 Qz1ece.
Import Qz1b29 Qz1b28 Qz463 Qz4b5 Qz38f Qz4ab Qz13ae Qz13af Qz6de Qz1b2a Qze59 Qz4c6 Qz17 Qz22 Qz2ff Qz31f Qz13b7.
Import Qzd8b Qzecc Qz1c9e.
Import Qz1b33 Qz4ac.
Import Base.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Import extra.
Import Qz12b5 Qz1177 Qzdf8.
Import Qz1ecd Qz1b2a Qz13b7.
Import Qz1c8b Qz1ecf Qz6c9 Qz6c8 Qz6c7 Qz12c7 Qz2b7 Qz6c4 Qz6c3 Qz6c6 Qz6c2 Qz64 Qz437.

Import Qz1ed0.
Import Qz1fed Qz949 Qz948.
Import Qz945 Qz1c47 Qz1b36 Qz1b32 Qz16c4 Qz2cb Qz468 Qz16b3 Qz944 Qzfcc Qz942 Qz2f4 Qz13b2 Qz1b35 Qz60f Qz865 Qz322 Qz350 Qz4ac Qz463.
Import Qz50 Qz946.
Import Qz13ae Qz100d.
Import Qz1b6c Qz1c49 Qz1c44 Qz467 Qz13af Qz46 Qz1b33 Qzd8a Qz17.
Import Qz1b24 Qz2da Qz2b2 Qz93e Qz4c Qz9ff Qzc.
Import Qz466 Qz461 Qz51 Qz2ee Qz4e0 Qz1d Qz7e Qz19d Qz5 Qz3 Qz31f Qz1a3 Qz45b Qz45f Qz4b3 Qz1b80 Qz1b89 Qze5 Qz2f5 Qz352.
Import Qz7f Qzecc Qzdb Qz1c9d.
Import Qz1fef Qz1ff6.
Import Qz16ba.
Import list.
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz1b71 Qz1b72 Qz1b74 Qz1b79 Qz1b7f Qz16c4 Qz16b3 Qz1698 Qz1242 Qz1247 Qzfcc SiteEm.
Import Qz1b80 Qz1fef Qz1ff0 Qz1ff1 Qz1ff2 Qz1ff3 Qz1ff4.
Import Qz1b89.
Import Qz1c48 Qz1c4a Qz1ff7 Qz1ff5 Qz1b33 Qz1ed0 Qz13b2 Qz13af.
Import Qz1b1d.
Import Qz351 Qz1b6c Qz1197 Qzec9 Qz11a9.

Import Qz9e0 Qz9e1 Qz322 Qz9d3 Qz94f Qz2a0 Qz8c.

Import Qz45a Qz457 Qz3c Qzf01.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf3f Qzf2b Qzd6c.
Import Qzf42.
Import Qz11aa Qz11a8 Qzedc.
Import Qz11ab Qz11ad.
Import Qz11af.
Import Qz11b0.

Import Qz1b26 Qz946 Qz1100.
Import Qz1c67 Qz1c68.
Import Qz1c6b.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qzd8a Qzd8d Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f.
Import Qz13ea Qz13eb.
Import Qz96c Qz96e Qz1b67 Qz44e Qz703 Qz1c6 Qz463 Qz1b68 Qz13b7 Qz1223 Qz62f Qz2e3 Qz251 Qz71c Qz70c Qz704 Qz850 Qz84d Qz2e2 Qz1c1 Qz2d4 Qz2c1 Qz869 Qz865 Qz70d.
Import Qz1c5a Qz2ce Qz4ea Qz1b66 Qz2db.
Import Qz1c5b Qz1c5c Qz1be7 Qz2f0 Qz1c5d Qz1c5f Qz1c60 Qz1bde Qz1c61 Qz1c64.
Import Qz1c58 Qz1bd8 Qz13ff Qz1403.
Import Qz1c66 Qz1bf5 Qz113c.
Import Qzf44 Qz31c.
Import Qz1fcc Qz190c Qz1ff8 Qz1fd5 Qz1c6a.
Import Qz1905.
Import Qz1ff9.
Import Qz1ffa Qz1fe0 Qz1fe1 Qz1f46 Qz1ffb.
Import Qz1b2a Qz60f Qz1b25 Qz1c69 Qz1c59.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fcb Qz1fc4 Qz13bf Qz13be Qz865 Qz1100 Qz850 Qz1ed0 Qz1ecd Qz1ecf Qz1fd6 Qz1fd7 Qz463 Qz1fd8 Qz1fd4 Qz13d3 Qz1b68 Qz1fd3 Qze8 Qz81 Qz82 Qze9 Qz12f3 Qz12f6 Qz12dd Qzcdb Qz869.
Import Qz1ffc.
Import Qz1fed Qz1ffd Qz1fec.

Import Qz1c8b Qz9e0 Qz1b29 Qz1b26 Qz6c9 Qz12c7 Qz1b2a Qz1d Qz17 Qz3 Qz5 Qz7e Qz46 Qz437 Qz22 Qz1 Qzdb Qz1a3 Qz50 Qz2ee Qz4b5 Qz4c6 Qz6c2 Qz6c6 Qz6c5 Qz6c4 Qz6c0 Qz1c8a Qz1c86 Qz5e8 Qz4c8 Qz5e7 Qz31f Qz5e9 Qz4ad Qz1b25 Qz1c6a Qz13b7 Qz1c6b Qz60f Qz38f Qz2b7 Qz19d Qz6c3 Qz6c7 Qz6c8 Qz2f5 Qz352 Qz1c69 Qz1c59.
Import Qzd8a Qz51 Qz1fcd Qz190c Qz190e Qz7f Qz1c5 Qz1c2 Qz251 Qz1bf Qz250 Qz1403 Qz13d2 Qz13ce Qz2a3 Qzc Qz10 Qze5 Qz2cb Qz5f Qz90.
Import Qz1fcf Qz1fce Qz1f46.

Import Relations.
Import Qzfb1 Qz1c00 Qzf43 Qz1fce Qz60f Qz865 Qz31c Qz13c1 Qzf44 Qz1c6 Qz1c5 Qz1 Qzd8a Qz46 Qz843 Qz2c1 Qz251 Qz2cd Qz1a3 Qz2ff Qz1fd5 Qzdb Qzf Qz2c4 Qz2f0 Qz1fcf Qz2e1 Qz2ca Qz2a3.
Import Qz1ffa.
Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import panSem.
Import Qz83a Qz843 Qz96c Qz96b Qz13a3 Qz5f Qz6d1 Qz4ac Qzedb Qz1219 Qze5 Qz46 Qzdb Qz2cd Qz4c Qz50.
Import Qz13cf Qzef9.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.


Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e.
Import Qz34d.

Import Qz47a Qz1207 Qzedb Qz11f6 Qz11d3 Qzd8a Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1.
Import Qz95e Qz485 Qz487 Qz47f Qz120b Qz324.
Import Qz489 Qz2b8 Qz2bc Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzed4 Qz1706.

Import Qz47d.
Import Qz11a8 Qz60f.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz2c8 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qzf9f.
Import Qz1b67 Qz113c.
Import Qz1f55 Qz1c6a Qzf43.
Import Qz1403.
Import Qz1b68 Qz1b66 Qz13cd.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz2ff.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qze9 Qz1d Qz5f Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7d Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Import Qz2c9 Qz2d3 Qz2e1 Qz2dc.
Import Qz2e3 Qzd2 Qzfe Qz14b Qzbc.
Import Qz462 Qz451 Qz2f2.
Import Qz463 Qz13d2.
Import Qz1c69.
Import Qz1f56.
Import Qz31f Qz19d Qz31a Qz440 Qz43e Qz6d9 Qz4c1 Qz38f Qz2f6 ProtectedGlobal Qz31d Qz4ac Qz444 Qz447 Qz351 Qz2f4.
Import Qz2b8 Qz1a3 Qz31c Qz6da Qz43b Qz441 Qz942 Qzee8.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import alist.
Import panProps.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz77 Qz31 Qz3ae Qz33d.

Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz434 Qz432.
Import Qz317 Qz318.

Import Qz346 Qz327 Qz323 Qz2f7.
Import Qz443 Qz447 Qz43c.
Import Qz1c6.
Import Qz611 Qz5ef.
Import Qz612 Qz62e Qz448.



Import Qzd8 Qz14e Qz58 Qz199.
Import Qz19a Qz122.
Import MessageFields Qz4a.
Import Qz258 Qz172.
Import Qz2a7.


Import Qz2f8.


Import Qz10dd.
Import Qz112d.
Import Qz10de.
Import Qz38f.
Import Qz1143 Qz34f.
Import Qza3 Qz3c Qz4c Qz4d.
Import Qz1a5 Qz1a9 Qz1bd Qz1a7.
Import Qz170 Qz18a Qz11.
Import Qz113a Qz1221.
Import Qz1c0.
Import Qz1c1.
Import Qz1c2 Qz1c4.
Import Qz451.



Import Qz1f56 Qz1ffe Qz457.
Import Qz11ab.
Import Qz1b68 Qz1bd7.
Import Qz1c56 Qz1bea Qz1be3 Qz1be6 Qz1be8.
Import Qz1bfd Qz1bf5 Qz113c.
Import Qz1c03.
Import Qz1c00 Qzfad.
Import Qz13ec Qz13fa Qz484 Qz481 Qz1401.
Import Qz1fff Qz1bd8 Qz1c58 Qz1c6a Qz1c69.

Import Qz2000 Qz45a Qz1be7.
Import Qz18f9 Qz18fa.
Import Qz13fd Qz18fd.
Import Qzedc Qz13fb Qz18fe Qz1901 Qz1902.

Import Qz1911 Qz1b90 Qz1793.
Import Qz1beb Qz1b91 Qz1b19 Qz13d2 Qz1b09 Qz1b08 Qz13a3 Qz1b10 Qz13d6 Qz13ce Qz1b0a.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qzf03 Qz50e.
Import Qz710 Qz711 Qz71a.
Import Qzf06 Qzf07.
Import Qz1bec Qzf08 Qzf2b Qz1403.
Import Qz1c68 Qz1c59 Qz62f Qz13c1.
Import Qz2002 Qz2003 Qz13ff.
Import BBJump Qz2005 Qz1402.
Import BBSwap Qz2007.
Import Qz2008 Qz2009 Qz1fce Qz190e.
Import Qz200a Qz200b.
Import Qz200c BBPc.
Import Qz200d Qz200e Qz1bbf.
Import Qz200f Qz2010 Qz2011 Qz2012 Qz1c96 Qz1414 Qz1c6b Qz1c08 Qz1c11.
Import BBCopy Qz2069.
Import Qz12dd Qz65a Qz13ac.

Import Qze00 Qz17b8 Qz466.
Import Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz13e8 Qz260.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz195f Qz196d Qz196e.
Import Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz1c29 Qz16dc.



Import Qz456 Qz455 Qzf3f Qzf3a Qz454 Qz25f Qz1b Qz44c Qz453 Qz2c3 Qzf40.
Import Qz1775 Qzf41.
Import Qz321 Qz34d Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b.
Import Qz1969 Qz2020 Qz195b Qz12c7 Qz1912 Qz195a Qz1958 Qz1957 Qz1965.
Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz1c81 Qz1c80 Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzd9 Qzef9 Qz324 Qz29f Qz1197.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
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

Import Qzdd6 Qz1686.

Import Qz400 Qz401.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba.
Import Qzdff Qze00.
Import Qzde9.
Import Qzed4 Qz4f4.
Import Qz1009.
Import Qzed3 Qz17bb.



Import Qz172.
Import Qz11 Qz11ef Qz95d Qz8f.
Import Qz11f2 Qz1a7 Qz120f Qz18a.
Import Qz613.

Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz101b Qzfbc Qz1015 Qz1a4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz195c Qz2019.


Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b.
Import Qz2039 Qz203a Qz47e.
Import Qz2f9 Qz203b Qz203d Qz1ae6.
Import Qz203e Qz202e.
Import Qz320 Qz46b.
Import Qzf44.
Import Qzf45.
Import Qzf48 Qze5e.

Import Qz65a Qz659 Qz5f7.

Import Qz442.



Import Qz203f Qz13c6 Qzdf8 Qz1a6d.
Import Qz1e86 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz2043.
Import Qz2044 Qz2046 Qz201d.
Import Qz13a1 Qzf46 Qz13a2.
Import Qz2dc Qz84e.


Import Qzf39.
Import Qz60 Qz457 Qz250 Qz45a Qz47c.

Import Qz459 Qz25f Qz456.
Import Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz960.
Import Qz2047 Qz1a6f Qz961 Qz19.
Import Qz1247 Qz16f1 Qz2048 Qz94b Qz16db Qz7.
Import Qz204a.
Import Qz9ff.

Import Qz440 Qz444 Qzee9 Qz942 Qz436 Qz703.
Import Qz466 Qz1097 Qz45f Qz12c7.
Import Qz139f Qz940 Qz454.
Import Qz13a4 Qzf4a Qzf49 Qz13ac.
Import Qz453 Qz452.
Import Qzf4e.


Import Qz504 Qz502 Qz4eb.
Import Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0.
Import Qz35 Qz36.

Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzd9 Qzed7 Qz324 Qz29f Qz1197.
Import Qzefc Qz1709 Qz1963 Qzf4b Qz1aca Qz479 Qze1d Qz9fd Qzdeb.
Import Qz1425 Qzf31.
Import Qz1217 Qz113c.
Import Qz117c Qz319 Qz43b Qz2f4 Qz434 Qz43c Qz43a Qz431.
Import Qz1ea2 Qz1ea1 Qz201a Qz206a.
Import Qz204e Qz206b.
Import Qz869.
Import Qz60f Qz94a Qz850 Qz1100 Qz865 Qz1a3 Qzf43 Qzf47 Qzf4c Qz455 Qzf4d Qzf3f Qzf3a Qz4d1 Qz516 Qz5f2 Qz349 Qz4be Qz31c Qz44b Qzd8a Qz355.
Import Qz863 Qz2f7 Qz13ad Qz13bd Qz63b Qz13b3 Qzec9 Qz947 Qz34b Qz93b Qz13b2 Qzd8c.
Import Qz1c53 Qz1b68.
Import Qzedb.
Import Qz2b3 Qz2b0 Qz29a Qz2a7.
Import Qz2b4.

Import Qz967 Qz6d1.

Import Qz1af1.
Import Qz2ad Qz963 Qz964.
Import Qz2ae Qz1af2 Qzd90 Qz72 Qz966 Qz962.


Import Qz2c2 Qz2bf Qz2bb.
Import Qz125 Qz124 Qz1c2 Qz90.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz2b5 Qz152.
Import Qz2cf.
Import Qz2d0.
Import Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da.
Import Qz2e3 Qz2de.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51.
Import Qz2f1 Qz2f3.
Import Qz2a3 Qz322 Qz34e Qz1c8 Qz19d Qz1d.
Import Qz22.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1aea Qz843.
Import Qz1af7 Qz1aff Qz1ade Qz968 Qz965 Qz1afd Qz1adc Qz1ada Qz39b Qz10a8.
Import Qz1b00 Qz1b02 Qz1b03.

Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz1218 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13bf Qz13c7.
Import Qz13cb Qz2db Qz2ce Qz4ea Qz2cb.
Import Qz950 Qz1c6.
Import Qz1b08 Qz13d2 Qz13cc.
Import Qz2031 Qz4ac Qz96c Qz96b.
Import Qz34c Qz196 Qz1a2.
Import Qz34d.
Import Qz44c.
Import Qz204d Qz2032 Qz2049 Qz44d Qz13c1 Qz2c4 Qzd91.
Import Qz13be Qz2e4.
Import Qz1f55 Qz1b69 Qz1c54 Qz1b67 Qz13cd Qz2cd Qz44e Qz13a3 Qz1219 Qzef9 Qz13ce.
Import Qz206c Qz200d Qz437 Qz202c.
Import Qz206d.
Import Qzd7 Qza8 Qz63 Qz1f Qz153 Qz3e.
Import Qz18 Qz131.
Import Qz155 Qz14e Qzd8.
Import Qz156 Qz3d.


Import Qz169.
Import Qz158 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.

Import Qz150.
Import Qz579 Qz578 Qz535.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz1ac1 Qz15a Qz157.
Import Qz17b Qz15e Qz644 Qz181 Qz1b Qz989.
Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.
Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.
Import Qz1aeb.
Import Qz1aef.
Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz657.



Import Qz4f1.
Import Qz13e8 Qzed8.

Import Qzf61.
Import Qzfae Qz13c8 Qz13bf.
Import Qz13c9 Qzed3 Qzeda Qzf20 Qzed9 Qz4f8 Qz4f4 Qzf21.
Import Qz1a8 Qz4fa.


Import Qz19b7.
Import Qz11fa.
Import Qz1b91.

Import Qz1c16.
Import Qz71.
Import Qz1c22 Qz1c19 Qz13e9 Qz2f9 Qz1853 Qz1c21 Qz1c18 Qz1b2b Qzfb8 Qz1250 Qz1c03 Qz45.
Import Qz4e9 Qz1c0a.
Import Qz1c26 Qz1793.
Import Qz1c31 Qz1c36.

Import Qzdff Qz1c35 Qz253 Qz1b92.


Import Qz1c15 Qzfc9 Qz1be Qz1569 Qz1bb9 Qzed6 Qz1a4 Qz1918 Qzf95.
Import Qz1c39.
Import Qz1c3c.


Import Qz1c3d Qze7a Qz1c3e.

Import Qz1be5.
Import Qz1d64.
Import Qz1bd6 Qz13ff Qzf30.

Import Qzf24.
Import Qz11a9 Qzedc.
Import Qz11aa.
Import Qz458 Qz9df.
Import Qz206e.
Import Qz206f Qz2070 Qz200f Qz206d.
Import Qz1bbd.
Import Qz944.
Import Qz100e Qz8cb Qz1ca4 Qz392.

Import Qz4f0 Qzd8 Qze4 Qz4ed Qz4d.
Import Qzf1e Qzf04.
Import Qz11f8 Qz11f6.
Import Qz1c32 Qz47e Qz2d7 Qz4ab Qz6de.
Import Qz1c42 Qz1140.
Import Qzf5e Qzf23.
Import Qz11d3 Qz1908 Qze5f.
Import Qz1c2d Qz1c45 Qzdc8.
Import Qzf56.
Import Qzf54 Qzf59.
Import Qzf5a.
Import Qz1afd Qz1af6 Qz1957.

Import Qz1b1c Qz1b69 Qz44b.

Import Qz1b1d Qz1b25 Qz4ac Qzee9 Qz440 Qz444 Qz117c Qz322.
Import Qz1b6b.
Import Qz1b6a Qz449 Qz2b9.

Import Qz1b24.
Import Qzef7 Qz4b7 Qz2b4 Qzeba Qz4ea Qz39b Qz64 Qz2b2 Qz950 Qzede Qzd91.

Import Qzd8e Qzf5b Qzee0 Qza8 Qz198 Qz49.

Import Qzf53.
Import Qz9b0.

Import Qz259 Qz25a Qz354 Qz355 Qz353 MessageFields.


Import Qz1c46 Qz1c4b Qz13af Qzeed Qz1b00 Qz1b8e Qz13ae.
Import Qz1c4c Qz1b33 Qz2ee Qz1b8f Qz1425.
Import Qzf68 Qz96d Qz2b0.
Import Qzd8a.

Import Qz1ab6 Qz1aec Qz1ab4 Qz1ac6 Qz1ac4 Qz16e7.
Import Qz1b14 Qz1b16 Qz13ec Qz13ea Qz1b13 Qz1b06 Qzedb Qz4eb.
Import Qz1b17 Qz1b18 Qz13ee Qz1402 Qz2df Qz2d9 Qzed0 Qz2da.
Import Qz13d4 Qz13c4 Qz1218 Qz1219.
Import Qz13cb Qz13be Qz843.

Import Qz1b0f.
Import Qz1b1a Qz13d6.
Import Qz1c3f Qz1b09 Qz1b10 Qz1b03 Qz1b0a Qz1b12.
Import Qz13a3.
Import Qz1c4d Qz1c9c.
Import Qz1c9e Qz16ba Qzecc Qz1965.




Import Qz1c3a Qz484 Qz481 Qz482 Qz483 Qz256 Qz123d Qzd95.
Import Qz1c38 Qz1f24 Qz1c37 Qz95d Qz1b.
Import Qz13cc Qzf43.
Import Qz1b90 Qz1c30.
Import Qz1c9b Qz1c99 Qz946 Qz1c41.

Import Qz1ca1 Qz1ca0 Qz1919.
Import Qz971 Qz461 Qz96b.
Import Qz2c4.
Import Qz1c52 Qz150 Qz250 Qz1ad0 Qzf0a Qz1217 Qz1af8.
Import Qz1b68 Qz1c54 Qz1208 Qz13ce Qz1b08.
Import Qz1bec Qz13cd Qz1b66 Qz1b19 Qz1403.
Import Qz1bed Qz1bd8 Qz1bd7.
Import Qz1b67 Qz1c40 Qz13d2 Qz1c4e.
Import Qz1bf6 Qz1bea Qz1be8 Qz1c6.
Import Qz1c55 Qz1b9f Qz1be6 Qzf0b Qz1a51 Qz1be3.
Import Qz1bfe Qz1bae.
Import Qz1c57 Qz1c56.
Import Qz1bff Qz1bfd Qz1c59 Qz62f.
Import Qz1c09 Qz1c08 Qz1c6b.
Import Qz1c0b Qz1bbf.
Import Qz1c12.
Import Qz1c11.
Import Qz1c72.
Import Qz1c98 Qz1c97 Qz1c96.
Import Qz1c24 Qz1c23 Qz1c17 Qz1c14 Qz100d.
Import Qz1ca3.

Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz3c.

Import Qz45b.
Import Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz2e3 Qz2c2.


Import Qz1c9f Qz1c9a Qz1c3b Qz131 Qz2f0 Qzdf8.
Import Qz48b.
Import Qz1197 Qzef9.
Import Qz254 Qz24e Qz24b Qz24d Qz24a Qzc Qz10 Qz11 Qzce Qz7d Qzd6 Qzfd.
Import Qz255 Qz1c8.

Import Qz1ca5 Qz1c13.
Import Qz688.

Import Qz1f26 Qz1f25 Qz11a8 Qz1f27 Qz1ca6.
Import Qz1ca8 Qz1ca7 Qz1ca9.
Import Qz1caa Qz1cad Qz1cae Qz1cac Qz1cab.
Import Qz1caf.
Import Qz1f28 Qz1cb0.
Import Qz993 Qz52c.
Import Qz5c5 Qz525 Qz5ce Qz64b Qz649.
Import Qz17c Qz972 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz3a7 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz974.
Import Qz4d2 Qz9b6 Qz9b8 Qz4d1.
Import Qz67a.
Import Qz159 Qzcfd Qzae8 Qz464 Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qze51.

Import Qzf80 Qze1d.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qz1184.
Import Qzd62.
Import Qzd6b Qzdea.
Import Qz319 Qz1ad Qz1182 Qz43d Qz1171 Qz1181 Qzd75 Qzde6 Qzd0d Qzd19.

Import Qzcec Qz9b7 Qzd18 Qz9e3 Qz942 Qz890 Qzc97 Qzaea.
Import Qz186e.
Import Qz6b3.
Import Qzd63.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99c Qz5f2 Qz9b3 Qz7 Qz17.
Import Qz1a3 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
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
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Ast HostMemory.
Import Qz185f Qz1176 Qzc2c Qz1181.
Import Qzf6b Qz2bf Qzf6c Qzf6e.
Import Qze1e Qze48 Qzf73 Qze55 Qzd68 Qz4ab.
Import Qzf77 Qzefa Qze49 Qz9fa.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13.
Import Qzf80.




Import Qz1aa4.
Import Qz994.
Import Qz66e Qz9fc.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75.
Import Qzd82.
Import Qzded Qzd66.

Import Qzdfb.
Import Qzf0d.

Import Qzefd.
Import Qze90.
Import Qzde6 Qz1ad Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.

Import Qzea8 Qzea9 Qzeb6.
Import Qzeb8 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qz9ec Qz115b.
Import Qze93.

Import Qz116d.
Import Qz118a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194.
Import Qze14.
Import Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz16e9 Qz9fd Qz9f7 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1153 Qz1195 Qz116a Qz1169 Qz1a51 Qz1aa5 Qz1aa6.
Import Qzf81.

Import Qz52 Qz3e Qz39b Qz15d Qz3a7 Qz5f7 Qz70.
Import Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6.
Import Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz655 Qz525.
Import Qz5c6 Qz5c5 Qz562.
Import Qz656.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321.
Import Qz9cd Qz9e5 Qz99a Qz4da.
Import Qz9e6 Qzc17.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Import Qzcea Qz890 Qz9e3 Qzceb Qzaea.


Import Qzcec Qz1171.
Import Qz11a0 Qz1aac Qz1aad Qz1aab Qz1aaa Qz1aa7 Qz1aa8 Qz1aa9 Qzdea Qz116e Qz116c.

Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qz1183 Qzd6c Qz1158 Qz1157 Qz1155 Qzf17.
Import Qz1159 Qz115a Qz1185 Qz1188.
Import Qz1aae Qz1aa3 Qz1aaf Qzf76.
Import Qz13bb.
Import Qz159 Qz79b Qz5d2 Qz3ac.
Import Qz954 Qz510 Qz195 Qz60 Qz2a0.
Import Qz9ee Qzcde Qzcdf Qzc6c.
Import Qzb06.
Import Qz1d Qzeb4.
Import Qz191 Qz50.
Import Qz1ab1 Qz1ab0 Qzeb5 Qza12 Qzae9 Qz186f Qz946.

Import Qz2a5 Qz38f Qz2a3 Qz51 Qzc Qz10.
Import Qz72 Qz977 Qz119c Qz356 Qz119b.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz2b7.
Import Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz162 Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.
Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Import Qz1b91 Qz1b17 Qz1b19 Qz1b92.
Import Qz1793 Qz1b90 Qz1b08 Qz1af6 Qzf0b Qzde9.
Import Qz4b Qz2f9 Qz1853 Qz1c13.
Import Qz100e Qz1c12.
Import Qz1c0a Qzf95 Qz1bb9 Qz1c0b Qz1a3 Qz45.

Import Qz2f5 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250.
Import Qz1caf Qz1cb0 Qz1cad.
Import Qz1c15 Qz13d6 Qz1b10 Qz1c9a.
Import Qz390 Qz119d Qzc77 Qz1cb1.

Import Qzf31 Qzf33.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f.
Import Qz1bdd Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bdf.
Import Qz13d1 Qzed6 Qzdff Qz1be4.
Import Qz1be6 Qz1be9 Qz18fe Qz45e.
Import Qz461.
Import Qz1bea Qz1bd9.
Import Qzeda Qz4f8 Qz2b8 ProtectedGlobal.
Import Qz1bda Qz1bdb Qz4fa Qz484.
Import Qz7f Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.
Import Qz410 Qz1bdc Qz1a8.
Import Qz1bd4 Qzf32 Qz1bf5 Qz1bd6 Qz1be5 Qz466.
Import Qz1bf6 Qz1bf7 Qz1bf8 Qz1bf4 Qz1bf1 Qz1bf3 Qz1b14 Qz1bed Qz13cb Qz13e9 Qz13e8 Qz13fd Qz13ff Qzef8.
Import Qz1bff Qz1c03 Qz1c07 Qz1c08 Qz1bbd.
Import Qz5 Qz3 Qz1 Qzb Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Import Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Import Qz1197 Qza4 Qz2cd.
Import Qz1404 Qzfbe Qz1412 Qzfbd Qz7e Qz19d Qz2ff Qzd91 Qz4d Qz2e4 Qzda Qz152.
Import Qz1c00 Qz1c01.
Import Qz1c02 Qz1918 Qz12b5.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz81 Qz82 Qze8 Qz2f3 Qz8cd Qz10d5 Qz103b Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Import Qz139e Qz12f3 Qz12f6 Qz12dd.
Import Qz1b94.




Import Qz1bae.

Import Qz1bb6.
Import Qz1bb8 Qz1bbb Qzf95 Qzf9f Qz1bba.
Import Qz1bbc Qz1bbf.
Import Qz1bc0 Qz1bc1.
Import Qz1bb1 Qz1bc2.
Import Qz50e Qzed8 Qzedd Qzedf.
Import Qz1a4.
Import Qz1bc3 Qz1bc4 Qz1bbe Qz1bbd Qz11aa Qz11a8.
Import Qz1bc5 Qz1015 Qz106 Qze2 Qz1bc6 Qz1bc9 Qz18fe Qz472 Qz1401 Qzfbe Qz1412 Qzf97 Qzfad.
Import Qz100e.
Import Qz1c09 Qz1c0c Qz1bcd Qz1bcb.
Import Qz1bb9 Qz1c0a Qz1c03 Qz45 Qz1bd0.

Import Qz9f2.
Import Qz1915.
Import Qz1bac Qz1bff Qz1bfe.
Import Qz1c0b.
Import Qz1c0d Qz50b Qz1c0e Qz1c0f Qz1c10 Qz1c11.

Import Qz1bec Qz1911.


Import Qz1afc Qz1ade Qz1adc.
Import Qz357.
Import Qz1b04 Qz1af0 Qz1ab6 Qz16e9.
Import Qzd8.
Import Qz95b Qz1b05.
Import Qz14c7.
Import Qz1adb Qz172 Qz1b07 Qz1b02.

Import Qzdd9 Qzddf.



Import Qz1b15 Qz11fc Qz1ac6 Qz1aec.
Import Qz151.
Import Qz1af6 Qz1afd.

Import Qz1a51.


Import Qzeed Qz1425.
Import Qz1b1b Qz1b24 Qzd8b.
Import Qz1793.
Import Qz1b30 Qz1b2f.
Import Qz1b0e.
Import Qz15ba.
Import Qz170 Qz107.
Import Qz15d Qz15f Qz15b Qz93.
Import Qz15e Qz17b Qz17f.

Import Qz181 Qz17d.
Import Qz157.
Import Qz182.
Import Qz184 Qz185.

Import Qz517.
Import Qz518 Qz16f.

Import Qz526 Qz5c8.
Import Qz15c Qz1ab2 Qz16e7.
Import Qz1ab3 Qz16e6 Qz580.
Import Qz1cb4 Qz1ab4.
Import Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d.
Import Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fb Qz9f9.
Import Qz9fe Qzdee Qz599 Qze04.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qze0f Qz53e.
Import Qze10 Qze17 Qze0a.
Import Qze18.
Import Qze19 Qze1a.

Import Qze3d Qze39 Qze3c.
Import Qze44 Qze1f.
Import Qz98d.
Import Qze4c.
Import Qze50 Qze4d.
Import Qz657 Qz356.
Import Qz1caf Qz1cb0.
Import Qzf2c Qzf2d Qzf2f Qz4c4.
Import Qzf30 Qz13fc.
Import Qz13cb Qz13d2 Qz13be.
Import Qz1bb5 Qz1b9c Qz1bd5 Qz169f Qz978.

Import Qz1c55 Qz1be2.
Import Qz1bed Qz1b14 Qz1bd9 Qz1209 Qz45e.
Import Qz1be6 Qz13a3 Qz1be3.
Import Qz16a0 Qz12f8 Qz891 Qzd2f.
Import Qz13fd Qz13e9 Qz13fb Qzed7 Qz13e8 Qz1917 Qzede Qz1918.
Import Qz191a.
Import Qz1bf6 Qz1b17 Qz1b08 Qz1b0f Qz1b06 Qz1b0a.
Import Qz19b7 Qz1bf9 Qz1a1e.
Import Qz1cd4.
Import Qz1c5e.




Import Qz9d5 Qzd8f Qz62f.

Import Qz968 Qz965 Qz13ae Qz13af Qz13b0.

Import Qz1cd6 Qz1b8f Qz1b09 Qz1b00 Qz1c46 Qz1b12 Qz1b03.
Import Qz1b33 Qz1b1a.
Import Qz1b10 Qz1b19 Qz13ce.
Import Qz1100 Qz13d3 Qz1b66.
Import Qz1c99 Qz1b90 Qz1c41.
Import Qzcf3.
Import Qza15 Qzb33 Qzb34 Qzb1e.





Import Qz9c3 Qz9c4.

Import Qzb18 Qzb19 Qzb35 Qzb1a.
Import Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2.
Import Qzca3 Qzc98 Qzc6c.
Import Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d.
Import Qzd5e Qzcda Qzd5f.
Import Qzd54.
Import Qzd75 Qzd82.
Import Qze64 Qzdfa Qzcfa.

Import Qz115d Qz114d.
Import Qz115e Qz115b Qz1161 Qz1157.
Import Qz116c Qz116e Qz118a Qz1189 Qz118e Qz1190 Qz1191.
Import Qz4f3 Qz508 Qz3fb.
Import Qz180 Qz95d Qz253 Qz58.
Import Qz254 Qz96d Qz259 Qz507 Qz2b0 Qzdf2.
Import Qzdf3 Qzdf4 Qzd97 Qzd96.
Import Qzdf5 Qzdf0 Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qzf50 Qzf52 Qzf5f.
Import Qzf5e Qzf62 Qzf63 Qzf61 Qzf60.
Import Qzf68 Qzf6a.

Import Qzf91 Qzf92.
Import Qz11a7 Qz11b3 Qz11b0 Qz11b8 Qz11bd.


Import Qz11bf Qz11a3.


Import Qzf71 Qz970.
Import Qzf72.


Import Qzf8d.
Import Qzf8f.
Import Qzf90 Qzf8e.
Import Qzf93.
Import Qz11c1.
Import Qz109f Qz11d1 Qz11c0.

Import Qz1cdb Qz11d2.

Import Qz13bb.

Import Qzf41 Qz1cdc.
Import Qz1d44.
Import Qz1ca0 Qz1d45.
Import Qz1d46 Qz1d49.
Import Qz1d4a Qz1d4b Qz1d42 Qzf54.
Import Qz1d4c Qz1d50.
Import Qz1d53 Qz11be Qz1d39.
Import Qz1d58.
Import Qz1d59 Qz2ce.
Import Qz1b68 Qz1d5a.
Import Qz1d5b Qz11ab.

Import Qz1d5c.
Import Qz1d5d Qz45a Qz2c4 Qz457.
Import Qz1d69.

Import Qz1cd2 Qz1cd3 Qz1cd5.

Import Qz2f8.

Import Qz1159 Qz1158.
Import Qz1cb3 Qz1aa9 Qz1cb2.
Import Qz126 Qz4e9.

Import Qz1203 Qz1ccf.

Import Qz11f7.
Import Qz1cd1 Qz11f8 Qz1cd0 Qz1c9a Qz1cad.
Import Qzf38 Qzf36.
Import Qz1acf Qz1207 Qz1205 Qz11d3 Qz1206 Qzf3a Qzf3f.
Import Qz1ad0.
Import Qz13d6 Qz11da.
Import Qz1aa7.
Import Qzf73.

Import Qzf74 Qzf0f.
Import Qzf83 Qzf84 Qzf75.
Import Qzf85.
Import Qz116d Qz1170.
Import Qz1192 Qz11b4 Qz1156 Qz1155 Qz115a Qz11ba.
Import Qz11bc.
Import Qz18a.
Import Qzf81 Qz11bb.
Import Qz1cb1 Qz1403 Qz1197 Qz113c Qz13cd Qz13cc.


Import Qz154 Qzdec Qzdeb.
Import Qze49 Qze1e Qze48.
Import Qzefe.
Import Qz1643 Qz1639 Qz15e6 Qz1642.
Import Qz1622 Qz1640 Qz1626 Qz15f4.
Import Qz1623 Qz17af Qz163a Qz161e.




Import Qz93c Qz93d.
Import Qz945.
Import Qz63b.
Import Qz1f28 Qz1d6b Qz170e Qz1f29 Qz1cb5 Qz1a70 Qz1569.
Import Qz31d Qz43f Qz2f6.
Import Qz441.

Import Qz443 Qz5ef Qz5f1 Qz5ee Qz60b Qz60e Qz347 Qz60d Qz60a.
Import Qz72 Qz71 Qz8 Qz4.
Import Qza Qz433 Qz9 Qz1b0.
Import Qz440.

Import Qzeae.
Import Qz460.

Import Qzeaf.
Import Qzf6b.
Import ReachReturning Qzf87.


Import Qzf1b.
Import Qz2072 Qz1f2a Qz1d6a.
Import Qzf86.
Import Qzed4.
Import Qzf6d Qze00 Qzdff.

Import Qzd95.
Import Qz1be Qzdf1 Qzf1f Qz94e.

Import Qzf6f.
Import Qza5 Qz2be.
Import Qz2bb.
Import ReachKey Qzf94 Qzf89 Qzf88 Qzf6e Qz2bf.
Import Qz5e2 Qz6c5 Qz31e Qz5e3.
Import Qz43b Qz43c.
Import Qz975 Qz1b1 Qza1.
Import Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c.

Import Qz980.
Import Qz4f8 Qz487.
Import Qz94b Qz1a8.
Import Qz94c Qz249 Qz473.
Import Qz94d.
Import Qz971 Qz255.


Import Qz160 Qz7d.
Import Qz2076 Qzf69 Qz1a5 Qzf70.


Import Qze14 Qz51f.
Import Qzefb Qze57 Qze5e.


Import Qz2078 Qz2077 Qz2075 Qz2074 Qz1919 Qz1f24 Qzf6c.
Import Qzf43 Qzf Qzf4f Qzf25 Qzed6 Qzf4e.

Import Qz1b96 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d.

Import Qz1b9f Qz1702.
Import Qz1ba6 Qz1ba9 Qz1703 Qz1baa.



Import Qz2081 Qz207f Qz207e Qz207d BBCall Qz207a Qz2079 Qz2082 Qz1b9b Qz1bb7 Qz1bb2 Qz1bb0 Qz1bab Qz1ba0 Qz1baf Qz1b97 Qz947.


























Import Qz2c6d.




Import Qz5f8 Qz630 Qz4b8 Qz5f6.
Import Qz99b Qz99c Qz9b3 Qz7.
Import Qz9bf Qz9c8 Qz4d9.
Import Qz43a Qz9cc Qz6b1 Qz655 Qz973.
Import Qz9e6.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz511.
Import Qzcd0 Qz1c7.
Import Qzc2f.



Import Qze62 Qze65.


Import Qze8a.




Import Qz11 Qz25a.

Import Qz1563 Qz156f Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773.
Import Qz1774.
Import Qzd89 Qz12cf.
Import Qzc31 Qz1247 Qzed0.





Import Qze67 Qze61 Qze68.
Import Qze71 Qze75 Qz5f5 Qz5fa.

Import Qzebb Qze8e.






Import Qz1113 Qzaea Qz5d6.
Import Qze83 Qze95 Qz903 Qze88.

Import Qzf17 Qzf18 Qzf19.



Import Qzea7.
Import Qze99.
Import Qz114e Qz114c Qzeff Qze9b.
Import Qz114f Qz1150 Qz1151 Qz1152.
Import Qzebf Qzebe.
Import Qzec1 Qzec3.
Import Qz1144.
Import Qz1134.
Import Qzdfd.


Import Qzde6 Qz43d Qz31a Qzd0d Qzd19 Qz9e3 Qzd18.

Import Qz5c5 Qz525 Qz5ce Qz64b Qz649.
Import Qz17c Qz5cd Qz562.
Import Qz3a7 Qz163.
Import Qz974.
Import Qz9b8.
Import Qzae8.
Import Qze6f.

Import Qzdfc.
Import Qze90.
Import Qzea3.

Import Qzea9 Qzeb6.
Import Qzeb7.

Import Qzded Qz994.

Import Qze92 Qzdfe Qze93 Qzdf9.
Import Qze9a Qze9c Qze9e Qzea0 Qze81.
Import Qz349 Qz9d7 Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db.
Import Qz9dc Qz653 Qz9dd.
Import Qz9d3 Qz9de Qz3a4 Qz4ce Qz659.
Import Qzd85 Qz9e1.
Import Qzd0f.
Import Qzdcd Qzdce Qzd8c Qz1c5.
Import Qz9d2.
Import Qzb02 Qz998.
Import Qzdd0.
Import Qzdd1 Qzc7 Qzca.

Import Qz49.
Import Qza12.
Import Qzbd.
Import Qz14f Qz17e.
Import Qze82 Qz1a6.
Import Qz52c Qz5c9 Qz5c7.
Import Qze84.
Import Qze96.
Import Qze98.
Import Qz125 Qz124 Qz1c2 Qz1bf Qz251 Qz90 Qzc.
Import Qz2cc Qz2c1.
Import Qz150 Qz2b5.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0.
Import Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db.
Import Qz2de.
Import Qz2e5 Qz2ed.
Import Qz350.

Import Qz463 Qz467 Qz462 Qz451.
Import Qz490.
Import Qz4ae.




Import Qz19f.




Import Qz6c0.

Import Qz6c7 Qz6c8.






Import Qze9d.



Import Qz186.
Import Qz5dd Qz78e Qzc77 Qz40a.
Import Qz17c4.
Import Qz17c8.
Import Qze8f Qze77 Qzdd5 Qze7f.
Import Qzf16.



Import Qz1133 Qze91 Qze94 Qzea1 Qzea8 Qz115c Qzeb8 Qz11d8 Qzec4 Qzec5 Qz1145 Qzec0 Qzea2 Qz1148 Qz17c5 Qz17c9 Qzeb9 Qz1146 Qz1149 Qzec6.
Import Qz17ca.
Import Qz2c6f Qz2c6e.



Import Qz13b2 Qz869.






















Import Qz17cc Qz17c3.



Import Qz516.

Import Qz9b5.



Import Qzcdb.

Import Qzced.



Import Qze60 Qz995 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9.
Import Qzde7 Qze66.
Import Qze69 Qze6b Qze6c Qze70.
Import Qze74.
Import Qze8d.


Import Qzd67.




Import Qz9d4.

Import Qzcef.
Import Qz17d1.

Import Qz996.

Import Qzce2.
Import Qzd61.





Import Qzcff.


Import Qzd69 Qz1443.
Import Qz17d5 Qz17d6.


Import Qz99a.

Import Qz9e5.
Import Qzce4 Qzce6 Qzce5.
Import Qz9b6.

Import Qz17d4 Qz17d3.


Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz46b Qz195.
Import Qz4d0 Qz194.
Import Qz4ba.
Import Qz316 Qz317.
Import Qz318 Qz319.
Import Qz17d9 Qz17da Qz2c6b.

Import Qz2084 Qz2083.
Import Qzdc8 Qz2c9.
Import Qz17d2 Qzd86 Qzdcb.
Import Qz9c1 Qz1fea Qzd77.
Import Qz1e1f Qz18a8 Qz1558.


Import Qz1fe2.

Import Qz1fe5.
Import Qz1fe8 Qz1fed Qz2c72 Qz1dae Qz1ea3 Qz1b28.
Import Qz743 Qz1fe7 Qz1fe4.
Import Qze8b.
Import Qzf51 Qz18bb Qz153.

Import Qz1fec Qzf42.
Import Qz2c73.


Import Qz2c75.
Import Qz2c74.
Import Qz6c1 Qz2cb.
Import Qz13b1 Qzee3 Qz4eb.
Import Qz1b26 Qz1b27 Qz1b29 Qz11e4 Qz1b2a Qze59 Qz6c2 Qz6bb Qzee2.
Import Qz46d Qz4b1 Qz4b4 Qz4af Qz4c.
Import Qzda Qz4c1.
Import Qz4ad Qz4c2.
Import Qz4c7.

Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb.
Import Qz6cb.
Import Qzd8d Qz984.
Import Qze80 Qzafd.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6d8 Qz6d1 Qz6dd.
Import Qz4ff.
Import Qz2ac Qz1ad.
Import Qzeaa Qzdca.
Import Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz2c8.
Import Qzde8 Qz73e.
Import Qzec8 Qz6d7 Qz469.
Import Qzef7 Qzd91 Qz4b7 Qzeba.
Import Qz1219.
Import Qz1965 Qz1147 Qz6db Qz6da Qz4ac Qz43e Qz444.
Import Qz1b25 Qz1b1d Qz1fcf Qz1ffd Qz121a Qz1b1c Qz10.

Import Qzefc Qz19a1 Qz1ad1 Qzf1c Qzf1d Qzef9 Qz25b Qzedb Qz17cb Qz174b.
Import Qzf1e.
Import Qz2b4 Qz2a6.
Import Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz2f1 Qz2e3.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzece Qzaef Qzecd Qzecc.
Import Qzecf Qzf64 Qzf65 Qz2ef.
Import Qz2c6c Qzf66 Qzf23 Qz1ace.
Import Qz2b8 Qz4b2.



Import Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qze01 Qz18a4 Qz18a9 Qz1e17 Qz1e19 Qz18be Qz1822 Qz9e0 Qz9df Qze89 Qzde9 Qze7d Qzebc Qz390 Qze7c Qzd8e Qz322 Qz38f Qz2a3 Qz4b9 Qz22 Qz60f Qz1e18.
Import Qz18c7 Qz1e27.
Import Qz1e20.
Import Qz1e26 Qz1e29 Qz18d3 Qz1830 Qz1502 Qz9b7 Qz1e2a Qz9ec Qz18e6 Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8.

Import Qzf2e Qz461 Qz466.
Import Qz18c0 Qz4b3 Qz52 Qz12c7.


Import Qz1435 Qzd64 Qzd63 Qz889 Qz6b3 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz992.
Import Qz151c Qz14f2 Qz1441.

Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qz6ac Qz15bc Qz6ae.
Import Qz1d8c Qz15cc.
Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz6c4.
Import Qz1da6 Qz1d8d Qz481.
Import Qz1da7.
Import Qz1c8 Qz464.
Import Qz1dab.
Import Qz1dac Qz9ff.
Import Qz1dc8 Qz1f5c Qz946 Qz1779.

Import Qz4d1 Qz4be.
Import Qz2cd Qz64 Qz4d2 Qz5f Qza6 Qz4d4 Qz4bb Qz2c7.
Import Qz4d5 Qz4da Qze6 Qz321.
Import Qzdcf Qz942 Qzfec.
Import Qzffd Qzee5 Qz2b2.
Import Qz31f Qz7f Qz944 Qz45f Qz9b4.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e ProtectedGlobal Qz2a5.
Import Qz431 Qz196 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz4c5 Qz3e Qz4bf Qz4d Qz468 Qzdd2 Qzd8a.
Import Qz1000 Qz1feb Qz2c70 Qzfff Qzd87 Qzd88 Qz34b Qz4d6 Qzdc9.
Import Qz1e41.
Import Qz6c6.
Import Qz1e6c Qz1dd0 Qz1dd1 Qz1c93 Qz1e42 Qz1967.
Import Qz1dc9 Qz1dca Qzdf8.
Import Qz195d Qz100d.
Import Qz1e45 Qz2c76 Qz1dc7 Qza4 Qz1da9 Qz1d8f Qzd62.
Import Qz2c77 Qz2c79 Qz1e43 Qz1e44.
Import Qz1d91 Qzd60 Qz1d90 Qz45b Qze7e Qz866.
Import Qz51 Qz177a Qz1250 Qz2a0 Qzfb8 Qz17c2.
Import Qze58.
Import Qz1ded.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.
Import Qzd66.
Import Qz15f0 Qzf0a Qz843 Qze5.
Import Qzc2d Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz46 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qzc30 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51 Qz13e7.
Import Qz15c6 Qz15c4 Qzf0b Qzd6b Qz1554 Qz15bb Qzd68 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd6c Qzd78 Qz9f7 Qz14ec Qz9fc Qz1444 Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd5c Qzd46.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494.
Import Qz14e8 Qzd57 Qzdd9 Qz1550.
Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.




Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz19e2 Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.


Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1dd0 Qz1dce Qz1dc8 Qz974 Qz5c9 Qz5c7 Qz12 Qz1a62 Qz654 Qz98d.
Import Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz9fa Qzd77.
Import Qz1e46 Qz19b6.

Import Qz1e50 Qz1e61 Qz1ed9 Qze89.
Import Qzefc.
Import Qz1e5c.
Import Qz1ee0.
Import Qz1ee1 Qz1edf Qz1f5c Qz1779.
Import Qz2c78 Qz2c7b Qz1ee6 Qz1738 Qz1de6 Qz2c79.

Import Qz2c7e Qz2c7d Qz2c7c.


Import Qzf0a Qz843.
Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18be Qz1599 Qz4c6 Qz4c8 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz13e7 Qz390 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18c4 Qz18c7 Qz18c9.
Import Qz18bb Qzd68.
Import Qze6.
Import Qz191 Qz1c92.
Import Qz3a6 ProtectedGlobal Qz3a5 Qz248 Qz82e Qzd95.
Import Qz2a5 Qz1014.
Import Qz18ca.
Import Qz95b Qza18 Qza4 Qz14f Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f.
Import Qzfe4 Qz684.
Import Qz63c Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz1424.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qzd66 Qz889.
Import Qz11fa Qzdea Qzf0b.
Import Qz1e47 Qz1758 Qz1915 Qz1ad2 Qz1eda.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz69e.
Import Qz17c Qz161 Qz67d Qz186 Qz183.

Import Qz9fc.
Import Qz9f2 Qz6b0 Qz681.

Import Qz1ede Qz1edd Qz1e44.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz16e9 Qz17f5 Qz437.
Import Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.
Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz50 Qzdf8.
Import Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz2bf Qz4c7.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e0e Qz1e07 Qz1e08 Qz1e0a Qz5dd.
Import Qz1e0c.
Import Qz8c Qz1ad Qz3ac Qz2f9 Qz7 Qz4bf Qz1804.
Import Qz10f1 Qz4be Qz16d2.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz46b Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812.
Import Qz180b Qz180c.
Import Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5ea Qz5eb Qz5f7 Qz16c7 Qz3ff Qzee6 Qz1250 Qz1918 Qz484 Qz482.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz1247 Qz1 Qzdb.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.
Import Qz1e12 Qz1e11 Qz1e05 Qz1e06.

Import Qz1dfb Qzee6 Qz1dff Qz1e02 Qz1dfe Qz3b0 Qz1df7 Qz1df9 Qz1c8f Qz1c78 Qz1c77 Qz1c8c.
Import Qz177a Qzfb8 Qze1d Qz866.
Import Qzefd Qz657 Qz17c2 Qzd78 Qz9fa.
Import Qz19f7 Qzd66 Qz183 Qz1627 Qze7e.
Import Qz431 Qz1233.

Import Qz29d Qz99a Qz6b7 Qz634.
Import Qz1e0c Qz1da5 Qz1da6 Qz1e44 Qz1e61 Qz1e60 Qz1d91 Qz1de8 Qz6c4 Qz1e66 Qzdf9 Qzd57 Qzd59 Qz437 Qz9ec Qzced Qz5da Qzdfe Qzd62.
Import Qz1e67.
Import Qzca7 Qz5eb Qz9e6 Qz9e2 Qz46c.
Import Qz1bf.
Import Qz1017 Qz126e Qz93e Qz100e Qz100d Qz101c.
Import Qz1dc8 Qz10c6 Qz1de4 Qz195d.
Import Qz1de5 Qz3c Qz486 Qz30c Qz16db.
Import Qz5f2 Qz1dac Qz1deb Qz320 Qz46b Qz1738 Qz1dea.
Import Qz1250.
Import Qz1ee0 Qz1dec Qz17c7 Qz1a0e Qz1a0c.
Import Qzd6c Qzd6b Qz889 Qz6b0 Qzd64 Qzd63 Qzd68.
Import Qz1ee3 Qzca8 Qz9ed Qz9e5 Qz5ea Qz99b Qz1db0.
Import Qz1ee5 Qz1ee2 Qz1e03 Qz1dcd Qz1b65 Qz1247 Qz1eda Qzf0a Qz843 Qz19b6.
Import Qz1d90 Qz6af Qz9fd Qzd60 Qz9f7 Qz5c4.
Import Qzd65.
Import Qz1ede Qzdea.
Import Qz5e6 Qz1853 Qz13e7 Qz17f5 Qz17e Qz191.
Import Qz82e Qz465 Qz387 Qz6f.
Import Qze6.
Import Qz3e Qz16d1 Qzd95.
Import Qz2a0 Qz2f9 Qz199 Qz66d.
Import Qz2500 Qz1c92 Qz1c93.
Import Qz1e5c Qz1e4f.
Import Qz1ee1 Qz2c7f.
Import Qz2c80 Qz1dce Qz1758.
Import Qz6cd Qz973 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qzd0c Qzeb2 Qzeb1 Qzeb0 Qzeb3.
Import Qz249 Qzae9 Qz684 Qza12.
Import Qz18ca Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qzc2d Qzc30 Qz46 Qz2b7 Qz2ff Qz22 Qz6cc.
Import Qz4c9 Qz18d4 Qz464 Qz50 Qz18c0 Qzdf8 Qz18e4 Qz954 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.
Import Qz18e5.
Import Qz468 Qz350 Qz463 Qz467 Qz461 Qz45b Qz7e Qz19d Qz31f Qz2f5 Qz352 Qz39b Qz2ee Qz944.
Import Qz5 Qz1 Qz4a.
Import Qz51 Qz52 Qz3.
Import ProtectedGlobal.
Import Qz1b Qz150 Qze5 Qz49 Qz4d Qzdb.
Import Qz2c81 Qz18e6 Qz1ee4 Qz945 Qz2a5.
Import Qz31a Qz1840 Qz316 Qz5dc Qz78e Qz5dd Qz5db Qz40a Qz5d9.
Import Qz31c Qz1d Qz5e3 Qz43b Qz43c Qz1ad Qz319 Qz2f4 Qz12c7 Qz9ff Qz1a3 Qz4b Qz162.
Import Qz1ee6 Qz1de6.
Import HostMemory.
Import Qz1bd2 Qz1bd1 Qz1bcf Qz1c6 Qz2c4 Qzf44 Qzfc9 Qz944 Qz100a.
Import Qz1bd3 Qz45f Qzedb Qz10c9.
Import Qz3a3.
Import Qz25 Qz1b Qz3e Qz4c Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0.
Import Qz3f8 Qz26 Qz387 Qz6.
Import Qz3f9 Qz14f Qz19f Qz29f.
Import Qz29a Qz29c Qz29b Qz2a5 Qza3 Qz7f Qz4d.

Import Qz3fd.
Import Qz3fe Qz3ff Qz3b2 Qz3af Qz3b0 Qza6 Qz17e.


Import Qz1bd4 Qz4ef Qz3ac Qz1ad Qz2f9 Qz50e Qzfb9 Qz16ac Qz100e Qz1bce.


Import Qzfb8.

Import Qz72 Qz3ce Qz4f8.
Import Qzed7 Qz1197 Qz1c0a Qz1be5 Qz1bbd Qz1c12 Qz1403 Qz13ce Qzf95 Qz113c Qz1bb9 Qzed6 Qz1c0b Qz4e9 Qz1c03 Qz45.
Import Qzf17 Qz115f.
Import Qz1155.
Import Qz483.
Import Qz16a0.

Import Qz18cb Qz1757.
Import Qz1e51.
Import Qz1edf Qz19b8.

Import Qz18ea Qz1e24 Qz18be Qz1599 Qz18b4.
Import Qz2c83 Qz2c82 Qz1e25 Qzefd Qz1e61 Qz1553 Qz18ac Qz1441 Qz19b6 Qz1a0c.
Import Qz1d91 Qz1e44 Qz1853.
Import Qzf0b.
Import Qz599 Qz9fa Qz9f8.
Import Qzda0 Qzd9b Qze0f Qzd6c Qze15 Qze1d Qze14 Qzd78 Qzda9 Qz849.
Import Qze54 Qzdec Qzdeb Qzdea.
Import Qz2c84 Qze55 Qzf0a Qz843 Qz1ad2 Qz1bf9 Qz18bb Qze5.

Import Qz1736 Qz1545 Qz1543 Qz14be Qz154e Qz14f2 Qze63 Qzc2d Qzc30 Qzd66 Qz6b3 Qzd63 Qz6b0 Qzd64 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz183 Qz50.
Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.
Import Qz1823 Qz1822 Qz14f4 Qz9f7.
Import Qz17fc Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qzae6 Qz1562.
Import Qz994 Qz66d.
Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz6b1 Qz889.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz1e5d Qz1eda Qz14e9 Qz1edc Qzefa.
Import Qz1edd Qz1edb.
Import Qz1ee5.
Import Qz1ede.
Import Qz1d6b.
Import Qz1153 Qz1160.
Import Qz9f2.
Import Qz1e47 Qz2c85 Qz1d73 Qz1154 Qzdf9.
Import Qz2c86 Qz2c87 Qz993.
Import Qz1161.
Import Qz5ea Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz18e4 Qz954 Qz1918 Qzee6 Qz31a.
Import Qz1e5f.
Import Qz442 Qza4.
Import Qzfdb Qz109e Qzfe2 ProtectedGlobal Qz5fa.
Import Qz1e0d Qz1e0c Qze7e Qz866 Qz8c Qz659.
Import Qz1df1 Qz1e12 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.


Import Qzd0f Qzfd9 Qz400 Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10a3 Qz10eb.


Import Qz1ee4 Qz18ca.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qzc97.
Import Qz890.
Import Qzd18 Qz1ee6 Qzcec.
Import Qz1ee7.
Import Qz5e3 Qz5e5.
Import Qz5e2.
Import Qz6a3 Qz6a2 Qz3fa Qz3fc Qz7 Qz481 Qz482.


Import Qz6de Qz4d6 Qzd14 Qz4c6 Qz46.
Import Qz6ba Qz322 Qz4c9 Qz6cf Qz484.

Import Qz46c Qz46b Qz320 Qz3a5 Qz4cb Qz63 Qz1 Qz99b Qz5f5.
Import Qz1d92 Qz10b5 Qzd13 Qzd10 Qz2f0 Qz65a Qz10b4 Qz10a4 Qz19b Qzfdf.
Import Qz977 Qzfd8 Qz2c8.


Import Qz1e13.
Import Qz440 Qz6da Qz4ac Qz2f6 Qz38f Qz43b Qz441 Qz444.
Import Qz6db Qz6d1 Qz6d8 Qz9e0.
Import Qz1da2 Qz18e6.
Import Qz1da3 Qz6ca.
Import Qzd0e Qz4ce Qz5db Qz5d9.

Import Qz634 Qz5f9 Qz62f.
Import Qz4b3 Qz52 Qz464 Qz2b7 Qz466 Qz461 Qz51 Qz2b8 Qz4c1.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import Qzdb Qz5da Qz6b7 Qz2a3 Qzd0c Qzafd Qz9e2 Qz99a Qzaea Qz6c0 Qz5e9 Qz6b8 Qz4d1.
Import Qz9c3 Qz9b8.
Import Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae Qzc77 Qz31c Qz40a Qz9e4 Qz3 Qz431 Qz2ff Qz436 Qz891 Qzc61 Qzea7.
Import Qz6cb.
Import Qz5f2 Qzb19 Qz191 Qzd15 Qz2f4.
Import Qz18d0.
Import Qz975 Qz9b7 Qz2f5 Qz97b Qz6c5 Qz437 Qz22 Qz39b Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz1a3 Qz5 Qz162 Qz45b Qz1d Qz1a2 Qzd0d Qzd17 Qz13ba Qz4b Qzd19.
Import Qz1e14 Qz13bb Qz97c Qz983 Qz97e Qz5f.
Import Qz1e15.

Import Qze5.
Import Qz2c88 Qz97e.
Import Qz1e16 Qz1ee8.
Import Qz18e7 Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz46 Qz67b Qz183.
Import Qz18c8 Qz18c5 Qz654 Qz320 Qz6b8.
Import Qz1c1 Qz2ee Qz96e Qz180.

Import Qz2c86 Qz18ed Qz973 Qz972.
Import Qz18d3 Qz9b7 Qz466 Qz461 Qz464 Qz52 Qz50 Qz45f Qz45b Qz4b3 Qz17 Qz1d Qz19d Qz2ff Qzde9 Qz162 Qz18a4 Qzf0b Qz13e7 Qz1 Qz5 Qz3 Qz63 Qz18e6 Qz18e4 Qz954 Qz18ca Qz945 Qz2a5 ProtectedGlobal Qz482 Qz12c7.
Import Qz2c8a Qz2c89.
Import Qz2c8b Qz18d4.
Import Qz18c0.
Import Qz1e68.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Import Qz2c8c Qz2c8d Qz1de6 Qz1c13 Qzfb8.
Import Qz51 Qz3c Qz1b Qz30c Qz1853 Qz9ff Qz1250.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2c8e Qz2c91 Qz482 Qz1edf Qz1d9a Qz2c8c Qz1a2 Qz1250.


Import Qz973 Qz972 Qz5cd Qz5c5 Qz5c4 Qz562 Qz5c7 Qz186 Qz5c9 Qz5bb Qz2f4 Qz866 Qz4c1 Qz1c1 Qz51 Qz2b7 Qz45b.
Import Qz2c92 Qz2c86 Qzf76 Qz974 Qz1ad2 Qz2c84.
Import Qz6c4 Qz12b5 Qz1918 Qze85.
Import Qz100d.
Import Qz18b7 Qz175c Qz18b4.
Import Qz2c79 Qz1ede Qz1758.
Import Qz1dc9 Qz1de6.
Import Qz2c78 Qz1de5.
Import Qz46c.
Import Qz2c93 Qz1dca Qz1dc7 Qz18c0 Qz9ff.

Import Qz2500.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz1a6d Qz684 Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz4d.
Import Qz7 Qz3fc Qz3fa Qz6a3 Qz400 Qz6a2 Qz3fe Qz39b Qz17ab Qz9fd Qz9f7 Qzdea Qze1d Qze55 Qz843.
Import Qz96.
Import Qz13e7.
Import Qz2501 Qz1e8d Qz1853.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qze5 Qzf4e Qz1e85 Qz1e86 Qz93e Qz60 Qz8c Qz82e Qz65a.
Import Qz1a71.
Import Qz1e87 Qz1e89 Qz1e8a Qzde9 Qz50 Qzdb Qz324 Qz1 Qz2ff Qz4b Qz162 Qz46 Qz1e88.
Import Parameters.

Import Qzde7 Qzde8.
Import Qz2c94 Qz1e8b.
Import Qz63b.
Import Qz2c8b Qz2c8a.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qz18ad Qz67e.
Import Qz18f3 Qz65a Qz18f4 Qzd70 Qzde9.
Import Qz1e77.
Import Qz1922 Qz1642.
Import Qz1a65 Qz2c82.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1753 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz1758.
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18cc Qz1e23 Qz18ac Qzefd.
Import Qz2c84 Qz2c95 Qz1e24 Qzf76.
Import Qz2c86.
Import Qz2c85.
Import Qzd83.
Import Qz2c96 Qz2c92.
Import Qz17 Qz183 Qz161 Qz68b Qz19d Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz4be.
Import Qz682 Qzd57 Qz46 Qz4d.
Import Qz45 Qzdd6.
Import Qzdd7 Qz3c.
Import Qzc2c Qz15f Qz14f Qzddc Qz162 Qz93 Qz17e Qzdd8.

Import Qzdd9 Qzddd Qz196.
Import Qzdde Qz9b4.
Import Qz18f8 Qz18bb.
Import Qz1a64 Qze55 Qze1d Qz15ee.
Import Qzddf Qz1e76.
Import Qz2c97 Qz1e72.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8.
Import Qz18ed.
Import Qz466.
Import Qz4b3.
Import Qz2c89 Qz18d4 Qz18c0 Qz9ff.
Import list rich_list.
Import Qz124f Qz1242 Qz196 Qz976 Qz5e5 Qz50b.
Import Qz2c8a Qz2c8b Qz2c89.
Import Qz2c8d.

Import Qz1250.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1c87 Qz1e6f Qz1e73 Qz4c1 Qz866.
Import Qz1e8c Qz1e86 Qz1e8d.
Import Qz31f.
Import Qz4c7.
Import Qz6c4 Qz6c1 Qz6c0 Qz3d0.
Import Qz1c7b Qz16ac.
Import Qz2f4 Qz436 Qz1d.
Import Qz431 Qz435 Qz400 Qz437 Qz0 Qz5e2 Qz434.
Import Qz441 Qz62f Qz60f Qz5f Qz5f2 Qz5da Qz43c.
Import Qz1e8f Qz1c85 Qz1e8e.
Import Qz2a0 Qz3 Qz1 Qz46 Qz191 Qzc43 Qz17 Qz63 Qz2ff Qz58 Qz50 Qz19d Qz7e Qz684 Qz1a3 Qz162 Qz1a2 Qz8c Qz2b7 Qz4b.
Import Qz5.
Import Qz117e.
Import Qz2a5 Qz2f9 Qz3e.
Import Qz2c9a Qzde9.
Import Qz1e74 Qz2c99.

Import Qz2c9b Qz2c9c Qz2c98 Qz1dc9 Qz2c93 Qz101c.
Import Qz2c78 Qz1de5 Qz1247.
Import Qz2c9d Qz2c9e Qz2c8f Qz2c90 Qz2c91.
Import FunctionalExtensionality PropExtensionality.
Import Qz2c8f.

Import Qz1fe6 Qz6d2 Qz38f Qz17cc Qz18be.
Import Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qz4d0 Qz6d7 Qz2a3 Qz196 Qz4ba Qz2ee.
Import Qze5 Qz2b4.
Import Qzfdd Qzd06.
Import Qzea5 Qz891.
Import Qz1fe7 Qz9e0 Qzd18.
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qzce5 Qzce6.
Import Qz9f6 Qzcef.
Import Qzd24.
Import Qzd55 Qzd5b.
Import Qz7f.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz195 Qz60.
Import Qza18 Qza19 Qza1c Qz3c Qz1b.
Import Qzd4c Qzb24 Qz2a0 Qzd01 Qz9f3 Qzcf6.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf4 Qz2ff Qzd53.
Import Qz4d1 Qz9b7 Qz9ee Qzcdf.
Import Qzae8 Qz9c3 Qzcee.
Import Qz9b6 Qz9d3.
Import Qzcf2 Qz9f2.
Import Qzd5c Qzd54 Qzcf3 Qzd63 Qzd64 Qzd6b.
Import Qz2c9f Qz1e44.

Import Qz1e65 Qz1db0 Qzced Qz9e2 Qz9e5 Qz31f Qz5db Qz5d9 Qz1ba7 Qz1ba8 Qz437 Qz22.
Import Qz6b5 Qz9ec.
Import Qz29d Qz3 Qz2f5 Qz46b Qz99a Qzd57 Qz99b Qz17 Qz19d Qz7e Qz9b3 Qz40a Qz5f2 Qzd58 Qz46c Qz1a3 Qz5 Qz1d Qzd56 Qz6b7 Qz634 Qz9b4 Qz1a2 Qz8c Qz4b.
Import Qz1e68 Qz18f8 Qz18a4 Qz1e8c Qz1e73 Qzd68 Qz18f3 Qz19b6 Qz19b8 Qz1757 Qz1a64 Qz67e Qzd6c Qz39b.
Import Qz1e66 Qz1502 Qzd59 Qz1ee6.

Import Qz1fec.
Import Qz2c74.

Import Qz2c77.
Import Qz1873 Qzd70 Qz161 Qzd6a Qz889 Qz6b0 Qz6b1 Qzd66 Qz183 Qz9fd Qzc2d Qzde9 Qz162 Qz46 Qz6b3 Qzdb Qz1 Qz50.
Import Qz2c7c Qz1000 Qzdc8 Qz2c70.
Import Qz2c7e Qz2c7d.
Import Qz2ca0 Qz18ad.

Import Qz2ca5 Qz2ce5 Qz2cae Qz2ca3 Qz2ca4.
Import Qz2ce6 Qz2ce8 Qz2ce7.
Open Scope N_scope.


(* SetDelegationSiteRd with LogArr read from the floors4 scan: no delegation residual; bb51 consumes the shared warming package. *)
Theorem set_delegation_of_rd2 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
invoke_helper_named_s6(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(AtP:reached Qz1d.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(preparation_is_reached p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached depth_prepare en deleg_body(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in *.
assert(Same:memory_globals call=memory_globals p)by exact(eq_trans(delegation_reached_memory en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(reached_be _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(reached_be _ _ _ _ AtP);reflexivity).
destruct Sc as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & fence & first & owns & S & Ix & B88 & Pk & Cover & Opk & BsA & ArrF & Jp & StP & RdP & JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(registered_scan_same_data p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call child 112 msg ActC(scalar_frame_access call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold gas_cell;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:ordinary_recipient_cells call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr & L & Hh & A & B).
exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=preparation_outcome raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written & second & stop2 & head & last & te & ben & auths & count & r2 & CutBody).
pose proof CutBody as(H & Base & Order & St & New & Sg & Fg & Site & Ev & Good & Clock & End & _ & _ & _ & _ & Wh & Sh & _).
assert(Pcall:prep_links call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(prep_links_move s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh & aa & Hh & Alh & Limh & _).
pose proof(prep_links_written call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached Qz1d.entry_call start authorizations_loop head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base
(authorization_tables_initial head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a).
{ pose proof(proj1 Pcall)as(hpR & _ & _ & _ & HR & _ & _ & _ & _ & _ & MsgR & TopR & _).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold heap_ptr_at in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite frame_slot_offset by(pose proof(w2n_lt written);lia);lia. }
destruct(deleg_attempt_floors input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st & bsF & wsF & Vst & FromSt & Room & Sp & Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(message_prefix_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw & _ & _ & _ & Hw & _ & _ & W1 & W2 & W3 & W4 & W5 & _).
pose proof(warm_heap_unique _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(carried_storage_before p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9 & os9 & fs9 & wr9 & Hc9 & Alc9 & Limc9 & BsTx9 & TxF9 & FM9 & MF9 & FH9 & Gbs9 & Gts9 & _ & _ & _ & _ & _ & Bounds9).
destruct(tail_transaction_floor input ctxt s0 k st deleg_body call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0 & KL9 & LT9 & Jst9).
assert(KeepJ:forall key p0 u0,fixed_journal_global key ->reached initialized_attempt_tail st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(reached_keeps_key _ _ All _ _ _ _(path_code _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK & CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n heap_limit)by lia.
pose proof(block_key_above_record bs BsH9)as KLo.
destruct(initialized_tail_journal start st M(declaration_base _ _ _ D)Vst)as(buf09 & actual9 & stop09 & (Gj9 & _ & Cap9 & _) & _).
assert(JNames:forall hs,lreach authorizations_loop head valid_authority_body hs ->forall p0 u,reached valid_authority_body hs p0 u ->creation_journal_names u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(lreach_reached _ _ _ _ LexH))R0)as Full.
unfold creation_journal_names;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(warm_heap_unique _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(block_key_address bs)64).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log journal_bytes).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_ & _ & KW).
destruct(Bounds9 _ _ OwnLog)as(_ & _ & JWl).
assert(KHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(preparation_returned_open start p(proj1 M)AtP)as(o0 & ls0 & rt0 & child0 & t0 & m0 & Ro & Enter0 & Run0 & Ep & _).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(opened_root_layout input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_ & Lay0).
pose proof Lay0 as(_ & Ev0 & _).
pose proof Act as Act0;unfold active_child in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(initialized_block_nibble input ctxt s0 k st D Vst)as(bs0 & nib & Gb & Gn & RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys initialized_attempt_tail st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached initialized_attempt_tail st p0 u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(reached_keeps_key _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n heap_limit).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq & os0 & fs0 & ws0 & Hq & Alq & Limq & BsTx & TxF & FM & MF & FH & Gbs & _).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,watch a ->memory u a=memory head a) /\
prep_links u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child /\storage_before u tx fence /\tx_rows_ready u tx).
assert(SameJ:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:runtime_tables_owning x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@joint_same_data_rd _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached authorizations_loop head q u ->active_child u child).
{ intros q u Rq;pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold active_child;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(carried_storage_before call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GtsH & _);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:tx_rows_ready call tx)by exact(tx_rows_ready_same p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:tx_rows_ready head tx).
{ pose proof Fg as(_ & DomH & BeH & (hp0 & top0 & Hp0 & Ht0 & Le0) & KeepH).
pose proof(warm_heap_unique _ hp0 written Hp0 H)as E0;subst hp0.
apply(tx_rows_ready_low call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(authorization_tables_initial head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0 & aa0 & Hh0 & Alh0 & Limh0 & _).
assert(SubA:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(run_authorization_site head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(selection_site_joint_rd input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)
D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH
(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)
OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_ & Plast & _).
exact(prep_links_move last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End Qz2d6d.

Module Qz2d6e.
Import Qz18ad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e1f Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2d00 Qz2d01.
Import Qz2d02 Qz1740 Qz173f Qz1991 Qz1837 Qzd5e Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qz2d03.
Import Qz189a.
Import Qz1823 Qz1852 Qz1fea Qz13e5 Qzd57.
Import Qz2d04 Qz184f Qz2d05.
Import Qz2d06 Qzdc9.
Import Qz2d08 Qz1fe9 Qzf0b.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qz46 Qz183 Qz9b7 Qz39b.

Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Parameters.
Import Qz1564 Qz996 Qz1a2 Qz9ff Qz60 Qz2a0.
Import Qz1565.
Import Qz2d00 Qz173f.

Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qz2d0a Qz2d09.
Import Qz189b Qz1817 Qz1551 Qzde7 Qzd6a Qzd62 Qz154e Qz436 Qz162 Qz630 Qz1d Qz7e Qz19b Qz3a5 Qz249 Qz1a3 Qz5f Qz31c Qz60f Qz13e7 Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.
Import Qz13e5 Qz1e1f.
Import Qz751 Qz1853 Qz189a Qz4b.
Import Qz18ad Qz1822 Qzd77 Qzd6b.
Import Qzdc9 Qzdb.
Import Qz1fe9.
Import Qz1fea Qz1852.
Import Qz2d1c Qz2d1d Qz2d1e.
Import Qz2d1f Qz1ad2.
Import Qz173e Qz14f7 Qzd5c.
Import words.
Import asm.
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Import Qz19aa Qzc7f Qzc79 Qz9ff Qz6e2 Qzf Qz31c Qz2f5.
Import Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz248 Qz46b Qz2775 Qz181c Qz181b Qz2c8 Qz249 Qz31f.
Import Qz173f Qz1565 Qz996 Qz19b Qz191 Qz4da Qz1a2.

Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import Qz4be Qz4bf.
Import Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Import Qz17fb Qz1740 Qz173e Qz173d.
Import Qz2d20 Qz2d21 Qz2776.
Import Qz188d Qz220b.
Import Qz2cf9 Qz2d22 Qz2cf2.
Import Qz2d40 Qz2ce9 Qz46b Qz2f4 Qz1569 Qz99b.
Import Qz2d42 Qz2d43.
Import Qz2d2e.
Import Qz2d51 Qz2d53 Qz2d50 Qz2d52 Qz2d45 Qz2209 Qzee4 Qz943 Qz1853 Qz15b5.
Import Qz1822 Qz1875 Qz1823 Qz1819.
Import Qz1444.
Import Qz1879 Qz2d3d Qz2d3c Qz184e Qzd6e.
Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qzcff Qz2d2c.

Import Qz2d3e.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz2d0a Qz2d09.


Import Qz189a.
Import Qz2d44 Qz19a3 Qz2d2f Qz2d3b Qz198c Qzc7a Qz3a6 Qz1c7 Qz2204 Qz2d41.
Import Qz19a8 Qz2d56 Qz2d58 Qz2d57 Qz184b.
Import Qz1e18 Qz18b8 Qz2d59.
Import Qz1fea.
Import Qz2d5f Qz2d61.
Import Qz2d05 Qz184f Qz19a9 Qz2d66.
Import Qz2d06.
Import Qz2d67 Qz2d55 Qz2d68 Qz2d54.
Import Qz2d69 Qz2d6a.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_invocation_site with the environment seeds discharged. *)
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qz2d6e.

Module Qz2d6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz1827 Qz1837 Qz31c Qz46 Qz17e3 Qz1830.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd24 Qzc2f Qzd5e.
Import Qz183d Qz184a Qz1849 Qz10a8 Qzd4b Qz14f7 Qz184b.
Definition receipt_vector_seed {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
output_fields first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions first(w2n data+128) /\w2n bo+88<=w2n rcs /\
w2n rcs+w2n count*16+16<=w2n logs /\w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n arr /\
w2n arr+128<=w2n stable /\w2n stable+24<=w2n data /\
vector_words first logs logdata 0 16 /\vector_words first stable data 0 16 /\
vector_catalog_geometry first logs bs pl rows n bo arr (fun c=>c=ws).
Theorem first_receipt_vector_geometry input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_vector_seed first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_receipt_vectors input ctxt s0 k sys lower D Sys Cut U P)
as(b' & out & rcs & req & count & logs & logdata & stable & data & At' & _ & Space & Size &
Head & End & Stable & Data & Fields & Installed & Lw & Sw).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(output_fields(state_frame first) out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:installed_builder_regions first(w2n data+128)).
{ change(installed_builder_regions(state_frame first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:vector_words first logs logdata 0 16).
{ change(vector_words(state_frame first) logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:vector_words first stable data 0 16).
{ change(vector_words(state_frame first) stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req ltac:(cbn;tauto))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
destruct(initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub & rr & cnt & _ & _ & _ & Bs & _ & _ & Miss).
destruct(proj1(proj2(proj2 F)))as(hp & H & Fit & Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(raw_receipt_vector_geometry first hp bs pl rows n out req (fun c=>c=ws) logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity) ltac:(lia) L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qz2d6f.

Module Qz2d70.
Import Base.
Import panSem.
Import Qzdb Qz1fe9 Qz50 Qz179f.
Lemma message_sender_same_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->message_sender_region s bs tx msg fence first ->message_sender_region t bs tx msg fence first.
Proof.
intros Frame (sender & regions & Cell & Query & Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)Cell).
- exact(conj Query(runtime_tables_frame s t bs tx msg fence first regions Frame Tables)).
Qed.
End Qz2d70.

Module Qz2d71.
Import Base Classical.
Import words.
Import panSem.
Import Qzde9 Qzdc9 Qzdb Qz46.
Open Scope N_scope.
Definition environment_word (msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma empty_environment_frame {F}(s t:state 64 F)msg te:
empty_message s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->
empty_message t msg te.
Proof.
intros(Cap & Gap & Link & Zero) Keep;split;[exact Cap|split;[exact Gap|split]];
unfold gas_cell in *;rewrite Keep;auto;unfold environment_word;auto.
Qed.

Lemma creation_packet_environment {F}(site route:state 64 F)ls msg te packet stop:
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_message route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold gas_cell in Zero;rewrite Older in Zero by(rewrite frame_slot_offset by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_ & Gap & _).
apply(empty_environment_frame site route msg te E);intros a [->|[->| ->]];apply Older;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma environment_word_bounds {F}(s:state 64 F)msg te a:
empty_message s msg te ->environment_word msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros(Cap & Gap & _) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition empty_creation {F}(s:state 64 F)msg te:=
empty_message s msg te /\gas_cell s msg 104=Word(n2w 0).

Lemma empty_creation_frame {F}(s t:state 64 F)msg te:
empty_creation s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->empty_creation t msg te.
Proof.
intros(E & Code) Keep;split;[exact(empty_environment_frame s t msg te E Keep)|].
unfold gas_cell;rewrite(Keep _ (or_intror(or_intror eq_refl)));exact Code.
Qed.
End Qz2d71.

Module Qz2d72.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz1853 Qz1852 Qzd77 Qz1444 Qz9fd Qzc2d Qz162 Qzdb Qz46 Qz67e Qz67b Qzde9 Qzf0b Qz18bb Qzd68 Qz1 Qz4b.
Open Scope N_scope.

Definition creation_key_at_route {F}(s:state 64 F)bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem reserve_creation_key {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->cold_message_rows s bs tx fence ->created_warm_key_range s msg msg ->
message_tables_owning s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->creation_key_at_route t bs tx msg fence first(add_interval owns packet stop).
Proof.
intros Low (cold & added & Cb & Ct & Cready) (_ & key & lo & hi & hp & warm & Cell & H & _ & _ & Lo & Size & End & Query & Cw & Separated)
Tables Frame Growth.
destruct Tables as(h & os & fs & ws & P & Al & Max & Bl & Tx & Fence & After & Bound & Bs & Ts & B & T & W & Group & ND & Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
assert(Cold:os=cold).
{ apply(bound_instance_list_unique s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(bound_instance_list_unique s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(bound_instance_list_unique s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun (b:word 64)(len:N)=>b=lo /\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:message_tables_owning s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A);split;[exact R|].
intros b len d size [O|(-> & ->)] Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(instance_span s fence r d size (Cready r C) Seg);unfold segment_apart;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len [O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as <-.
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia) BG TG Dom Byte Keep)as G.
set(final:=fun b len=>add_interval owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ apply(runtime_table_restriction t bs tx msg fence first (add_interval wide hp stop) final);[unfold final,add_interval,wide;tauto|now apply seed_owned_runtime_tables].
+ destruct Query as(Fit & Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz514 Qz18ed Qz34b Qz7e Qz19d Qz3 Qz5 Qz2f9 Qz1793 Qz2ff.
Definition creation_deploy_operand {F}(s:state 64 F)bs tx msg fence first owns :=
deployable_key_region s bs tx msg fence first owns /\
forall key,has_word s(strlit "addr")key ->gas_cell s msg 32=Word key.

Lemma deployable_key_at_entry {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=guest_table ->has_word s(strlit "msg")msg ->creation_key_at_route s bs tx msg fence first owns ->
Qz7e.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
creation_deploy_operand (set_locals ls(dec_clock s)) bs tx msg fence first owns.
Proof.
intros C Msg (key & extra & Cell & Rows & Query)(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(w & -> & Local & _).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(frame_operand_cell s (strlit "msg")32 w Read)as(ptr & Named & Value).
unfold has_word in Msg,Named;rewrite Msg in Named;injection Named as <-;rewrite Cell in Value;injection Value as <-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as <-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h & os & fs & ws & Hp & Al & Max & _).
exact(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first h h _
Rows Hp Hp Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun a _=>eq_refl)).
Qed.


Theorem creation_key_from_wrapper {F}(site route:state 64 F) ls ptr bs tx msg fence first packet stop owns:
code route=guest_table ->owns bs 80 ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site)) route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
forall loc rt,Qz7e.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)loc rt ->
creation_deploy_operand (set_locals loc(dec_clock route)) bs tx msg fence first(add_interval owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold gas_cell in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia).
unfold gas_cell in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Bl & Tx & Mt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bs 80 Bs).
exact(deployable_key_at_entry route bs tx msg fence first _ loc rt C Named
(reserve_creation_key site route bs tx msg fence first packet stop owns ltac:(lia) Cold (Key Eq) Tables SiteFrame Span) Enter).
Qed.

Import Qz18ad Qz18b1.



Import Qz50 Qz51.
Lemma creation_key_data {F}(s t:state 64 F)bs tx msg fence first owns:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
creation_key_at_route s bs tx msg fence first owns ->creation_key_at_route t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key & extra & Field & Gr & Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h & os & fs & ws & H & A & Max & _).
exists key,extra;split;[unfold gas_cell;rewrite Mem;exact Field|split;[|exact Query]].
refine(reserved_tables_across_older_frame s t bs tx msg fence first h h _ Gr H _ A (conj(N.le_refl _)Max) _ _ Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition creation_process_seed {F}(s:state 64 F)bs tx msg fence first owns:=
creation_cold_rows s tx fence /\creation_key_at_route s bs tx msg fence first owns.
Lemma creation_process_seed_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->creation_process_seed s bs tx msg fence first owns ->creation_process_seed t bs tx msg fence first owns.
Proof.
intros E (S & K);split;[change(creation_cold_rows (state_frame t)tx fence);now rewrite E|].
exact(creation_key_data s t bs tx msg fence first owns (f_equal (@memory_globals F)E)
(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E) K).
Qed.

Import Qz2d71 Qzdc9.
Lemma creation_packet_seed {F}(site route:state 64 F)ls ptr msg te packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_creation route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(creation_packet_environment site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End Qz2d72.

Module Qz2d73.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz1853 Qzdb Qz46 Qzde9.
Open Scope N_scope.

Definition creation_placement {F}(s:state 64 F)msg :=
forall key,gas_cell s msg 32=Word key ->aligned 3 key=true /\w2n msg+176<=w2n key.

Lemma creation_placement_keep {F}(s t:state 64 F)msg:
gas_cell t msg 32=gas_cell s msg 32 ->
creation_placement s msg ->creation_placement t msg.
Proof. intros Eq Before key At;apply Before;now rewrite <-Eq. Qed.

Lemma creation_placement_at_route {F}(site route:state 64 F)ls ptr msg packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->creation_placement route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_ & k & lo & hi & hp & warm & Cell & H & Al & Floor & _).
apply(creation_placement_keep site route msg (Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as <-;auto.
Qed.
End Qz2d73.

Module Qz2d74.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz2026 Qz4d0 Qz7e Qz461 Qz50 Qz45f Qz45b Qz19d Qzd8a Qz17 Qz1d Qz1a3 Qz3 Qz5 Qz1 Qz2ff.
Open Scope N_scope.
Definition child_value:exp 64:=Var Local(strlit "child").
Definition deposit_test:=match creation_child_tail with Seq(If g _ _) _=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition restore_snapshot:=discard_call(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:creation_child_tail=
Seq(If deposit_test
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev child_value)
(Dec(strlit "err")One(Const(n2w 0))
(Seq deposit_catch_call(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return child_value))))))panLang.Skip)
(Seq restore_snapshot(panLang.Return child_value)).
Proof. reflexivity. Qed.

Local Opaque evaluate creation_child_tail deposit_catch_call.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition scoped_phrase (before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->launch_flow r ->after t.
Lemma scoped_seq A B C p q:scoped_phrase A B p ->(forall s,B s ->C s) ->scoped_phrase B C q ->scoped_phrase A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as <- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl (A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,state_frame t=state_frame s ->C s ->C t) ->
scoped_phrase B C q ->scoped_phrase A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as <- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma scoped_if A B g p q:scoped_phrase A B p ->scoped_phrase A B q ->scoped_phrase A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma scoped_set_ev (A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
scoped_phrase A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context (P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s /\has_word s(strlit "child")frame /\has_word s(strlit "msg")message.
Let active(s:state 64 F):=P s /\active_child s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s /\has_word s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start deposit_catch_call s ->active s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->active t.
Hypothesis restore:preserves_phrase root start P restore_snapshot.

Lemma return_child_keeps_P:preserves_phrase root start P(panLang.Return child_value).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _ <-;
match goal with |-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem placed_creation_tail:scoped_phrase named P creation_child_tail.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply scoped_if.
- apply(scoped_decl named named P);[|exact same|].
+ intros s v (Ps & Name & Msg) _;split;[exact(same s (set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold has_word in *;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+ apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
* apply scoped_set_ev;intros s v At (Ps & Name & Msg) E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold has_word in Name;rewrite Name in E;injection E as <-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold active_child;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v ((Ps & Ev) & Msg) _;split;[exact(conj(same s (set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At (A & Msg) E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply scoped_set_ev;intros s v At (Ps & _) _;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At (Ps & _) E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact Ps.
Qed.
End Scope.
End Qz2d74.

Module Qz2d75.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Import Qzd70 Qz18ad Qz1686 Qz34b Qz1853 Qz18c1 Qz2f9 Qz46 Qzdb.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_creation_clear:=Seq(discard_call(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Local Abbreviation clear:= (discard_call(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear after_creation_clear)).
Lemma bind_prefix_step {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b)s ->
exists pc ls rt v mid,Qz7e.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run (DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma dec_prefix_value {F} mark target (u s:state 64 F) key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u (Dec key sh e b)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem cleared_creation_prefix {F}(en site:state 64 F)msg tx fence:
mapped en ->has_word en(strlit "msg")msg ->storage_before en tx fence ->
caller_path (child_binding(strlit "process_message"))create_route site creation_body en ->
exists z,reached creation_body en after_creation_clear z /\
caller_path (child_binding(strlit "process_message"))create_route site after_creation_clear z /\
memory_globals z=memory_globals en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,gas_cell en msg 32=Word key ->has_word z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=child_binding(strlit "process_message"))in *.
destruct(bind_prefix_step mk create_route site en (strlit "snapshot") One (strlit "state_snapshot") [] target_decl eq_refl Path)
as(p & ls & rt & value & mid & (vs & Args & Look & Tick) & Snap & Step & DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 10(strlit "state_snapshot")eq_refl vs p ls rt Look (set_locals ls(dec_clock en))mid _ (proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v /\One=shape_of v /\caller_path mk create_route site (Seq clear after_creation_clear)(set_var(strlit "target")v d)).
{ exact(dec_prefix_value _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(shaped_one v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en (Seq clear after_creation_clear)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qz1853.path_seq_r _ _ mk create_route site _ _ caller Rc SeqPath eq_refl)as(z & Clear & Rest & Rz).
destruct(plain_call_none caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lookup)as ->.
assert(Empty:storage_before (set_locals env(dec_clock caller))tx fence).
{ refine(carried_storage_before en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(destroy_storage_empty_frame (set_locals env(dec_clock caller)) fin v Md (storage_before_empty _ tx fence Empty) Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:has_word d(strlit "msg")msg)by(unfold d,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(frame_operand_cell d (strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold has_word in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(gas_cell mid msg 32=Word w)in ReadCell;unfold gas_cell in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(gas_cell en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2d75.

Module Qz2d76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18b1 Qz18ef Qz18b0 Qz18af Qz18ea Qz18a4 Qzf0b Qz18bb Qz18a9 Qzd6b Qz67b Qz889 Qz6b0 Qz9fd Qz6b3 Qzd66 Qz8c Qz993 Qz2a0 Qz183 Qz63 Qz18ed Qz3 Qz5 Qz1d Qz17 Qz2ff Qz50 Qz19d Qz1 Qzd62 Qzd68 Qzdb Qz46 Qz162.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem created_mark_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(creation_cold_rows s tx fence ->creation_cold_rows t tx fence) /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
destruct(registered_transaction_owned_set_mode false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec (table_address stored) key (n2w 1)value wide (fun b len R=>or_introl(Base b len R)) Me
(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr & Catalog) & Words).
split.
{ intro Old.
assert(Seed:creation_cold_rows en tx fence).
{ change(creation_cold_rows(state_frame en)tx fence);now rewrite Entry. }
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Hi;unfold gas_cell;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0 & os & fs & ws0 & _ & _ & _ & _ & Fit & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
change(creation_cold_rows(state_frame mid)tx fence);rewrite Exit;split.
- exact(creation_set_keeps_storage en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(creation_set_keeps_account en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(registered_message_frame fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(runtime_table_restriction fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End Qz2d76.

Module Qz2d77.
Import Qzdb Qz1853.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d75 Qz18ad Qz2026 Qz2d74 Qz1741 Qz191 Qzd95 Qz4d0 Qz4d1 Qz6d7 Qz4b9 Qzc43 Qz630 Qz18c0 Qz466 Qz461 Qz51 Qz50 Qz464 Qz17 Qz1d Qz2ff Qz1a3 Qz7e Qz19d Qz31f Qz45f Qz460 Qz45b Qze5 Qz2f0 Qz162 Qz4b Qzde9 Qz5 Qz3 Qz1 Qz1a2 Qz9ff Qz196 Qza1 Qz3a3 Qz3a5 Qz63 Qz2a3.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Lemma finish_message_entry {F}(s:state 64 F) p ls rt msg:
code s=guest_table ->has_word s(strlit "msg")msg ->
Qz7e.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses (M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:global_word entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,calls_here q(strlit "state_restore")args ->preserves_invocation root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,has_word entry(strlit "msg")msg ->has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->calls_here q(strlit "create_finish")args ->
reached root entry q s ->P s ->Qzd8a.active_child s child ->frame_record child ->
Qz7e.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Hypothesis placed:forall s t fr,reached root entry process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr.
Local Opaque evaluate guest_table creation_child_tail deposit_catch_call.

Lemma create_restore_discard args:preserves_phrase root entry P(discard_call(strlit "state_restore")args).
Proof.
refine(mapped_invariant_check root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Theorem placed_creation_return msg tx fence (Q:state 64 F->Prop):has_word entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t /\Q t) ->
(forall s t,reached root entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(process_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r root entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute (move entry z M Data Dom Byte Initial))as(Pm & Key).
destruct(Qz1853.path_seq_r root entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & U & Close);rewrite Run in U;injection U as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry deposit_catch_call x ->
P x /\Qzd8a.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qzd8a.active_child out fr).
{ apply placed_deposit_catch;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> & Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ Visit) Bound Enter0) Here Visit Previous Active (placed _ _ _ Inside Child) Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail root entry P fr msg M same ev_write Catch (create_restore_discard [Var Local(strlit "snapshot")])
en _ last_ InTail (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End Qz2d77.

Module Qz2d78.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz18a4 Qzf0b Qzde9 Qz162 Qz13e7 Qz2ff Qz17 Qz1d.
Open Scope N_scope.

(* process_create_message installs the child in ev and restores the parent after
   create_finish. The registered packet only depends on the named heap roots. *)
Theorem registered_ev_update {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap (set_global(strlit "ev")v s) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(registered_table_heap_frame s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End Qz2d78.

Module Qz2d79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2026 Qz1 Qz18ad Qz2d77 Qz18a4 Qz18a9 Qzf0b Qz2f0 Qz437 Qz60f Qz9d6 Qz17 Qz1d Qz4d0 Qz162 Qz7e Qz461 Qz51 Qz50 Qz2ff Qz1a3 Qz9ff Qz19d Qz31f Qz12c7 Qz2d78 Qzde9 Qz45b Qz3 Qz5 Qze5 Qz4b.
Import Qz18b1 Qz1c87 Qz67b Qzdb.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition nonce_site_effect f:=forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_getter_effect:=forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->creation_cold_rows z tx fence /\ reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_commit_post (Q:state 64 F->Prop):=let f:=function_body guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z /\reg z /\forall a,watch a ->memory z a=memory en a.
Theorem registered_nonce_return_post (Q:state 64 F->Prop):
(forall s t,state_frame t=state_frame s -> Q s -> Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
nonce_getter_effect ->nonce_commit_post Q ->
Q last /\reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) (fun s=>Q s /\P s) M
(conj Cold(conj Init(fun _ _=>eq_refl))) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E (Q0 & Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg (C & R & W) Ev;destruct(Read en z v At Arg R C Ev)as(C0 & Final & Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg (C & R & W) Ev;destruct(Commit en z v At Arg R C Ev)as(Qend & Final & Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End Qz2d79.

Module Qz2d7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18ea Qz18a4 Qzf0b Qz18bb Qz18a9 Qzd6b Qz67b Qz889 Qz6b0 Qz9fd Qz6b3 Qzd66 Qz8c Qz993 Qz2a0 Qz183 Qz63 Qz18ed Qz3 Qz5 Qz1d Qz17 Qz2ff Qz50 Qz19d Qz1 Qzd62 Qzd68 Qzdb Qz46 Qz162.
Import Qz18b1 Qz2d75 Qz2d72 Qz1686 Qz2026 Qz2d76 Qz2f9 Qz1793 Qz7e Qz51.
Import extra.
Import Qz2d79 Qz1c87 Qz1a3 Qz7e Qz67e.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Definition marked_creation_target {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,has_word s(strlit "target")key /\gas_cell s msg 32=Word key) /\
creation_key_at_route s bs tx msg fence first owns /\creation_cold_rows s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition creation_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz4d0.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_site_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(function_body guestFn_modify_state_commit).


Definition creation_nonce_children_post (Q:state 64 F->Prop):=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz4d0.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_commit_post en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem marked_nonce_call_post (s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz4d0.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children_post Q ->evaluate(call,s)=(None,t) ->
Q t /\reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz4d0.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read & Commit).
destruct(registered_nonce_return_post en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold (or_introl Owned) Room Before Read Commit)as(Qend & Final & Keep).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(FrameQ fin (set_locals(locals s)fin) eq_refl Qend)|split];[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem marked_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz4d0.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(marked_nonce_call_post s t (fun _=>True) (fun _ _ _ _=>Logic.I) M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End Qz2d7a.

Module Qz2d7b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd8a Qz45f Qz1a6d Qz2021 Qz2028 Qz2029 Qz2d7a Qz2026 Qzdb Qz1 Qz18ad Qz2d77 Qz18a4 Qz18a9 Qzf0b Qz2f0 Qz437 Qz60f Qz9d6 Qz17 Qz1d Qz4d0 Qz162 Qz7e Qz461 Qz51 Qz50 Qz2ff Qz1a3 Qz9ff Qz19d Qz31f Qz12c7 Qz2d78 Qzde9 Qz45b Qz3 Qz5 Qze5 Qz4b.
Open Scope N_scope.

Import Qz1a72.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import Qz191 Qz4d1 Qz2a3.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_process_site:=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_restore_sites:=forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_plain_sites:=creation_process_site /\creation_restore_sites.
Definition creation_deposit_origin (call:state 64 F) ptr:=
exists finish install last val,
reached creation_body entry(function_body guestFn_create_finish)finish /\
reached(function_body guestFn_create_finish)finish creation_install_tail install /\
evaluate(creation_install_tail,install)=(Some(panSem.Return val),last) /\
reached creation_install_tail install(function_body guestFn_set_code)call /\
heap_ptr_at install ptr /\deposit_address install call ptr /\has_word install(strlit "msg")msg /\
w2n msg+176<=w2n ptr /\forall a,watch a ->memory install a=memory entry a.
Definition creation_call_sites:=creation_plain_sites /\
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin /\forall a,watch a ->memory fin a=memory site a).

Theorem placed_registered_return last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry Qz2a3.process_body s ->
evaluate(Qz2a3.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,watch a ->memory t a=memory s a) ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->creation_call_sites ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce ((Process & Restore) & Install) Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s v Ms (R & W);split;[exact(registered_ev_update s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At (R & W) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt & Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold has_word in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Ms) Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(returning_deposit_prefix P child Fr Move Heap Transfer call z ret Ms Active (Same s call eq_refl Ps) E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(registered_code_install site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia) Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj _ (proj2 ExecInit))))))))).
- unfold has_word;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Rs & Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key & Rt & Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key (Rs & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key Rs Owned Room Before Nonce Eval)as(Rt & Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R) W)as(Rt & Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End Qz2d7b.

Module Qz2d7c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qzd63 Qz18b1 Qz18ef Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz18d4 Qz18c0 Qz466 Qz461.
Theorem creation_read_cold_return (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>creation_cold_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
refine(creation_cold_older s z bs tx msg fence first owns (proj1 Reg) Protect Q (table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) _).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(creation_cold_setter body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
refine(creation_cold_older x z bs tx msg fence first owns (proj1 Reg) Protect Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=function_body guestFn_account_deployable in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_updates en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return (function_body guestFn_account_deployable) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val (or_introl eq_refl) deployable_body_checked).
Qed.
End Qz2d7c.

Module Qz2d7d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Example nonce_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) _ Init Cold).
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2d7d.

Module Qz2d7e.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz466 Qz18c0 Qz18e7.
Local Example pre_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem returning_registered_account_read body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W)) body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True) mid val
ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I) Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof. apply(returning_registered_account_read getter (or_introl eq_refl)). Qed.
End Qz2d7e.

Module Qz2d7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a6d Qz18a4 Qz18a9 Qzf0b Qz17 Qz1d Qz162 Qz7e Qz50 Qz1 Qzde9 Qz45b Qz3 Qz5 Qz4b.
Open Scope N_scope.


Import Qz1b0c Qz18cb Qzd68 Qz13e7.
Import alignment.
Theorem reserve_hashed_buffer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t (add_interval owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark & old & fresh & warm & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as <-.
(* The interval frame protects table reads above lo. Give the fresh-region
    frame an intermediate memory which already includes the scratch writes. *)
set(u:=set_memory(fun a=>if w2n a <? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(registered_interval_by_mode false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max) L F0 Ix (fun _ _=>eq_refl) eq_refl eq_refl _).
intros a Above End;change((if w2n a <? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(reserved_tables_across_fresh_region u t bs tx msg fence first hp top owns _ _ (proj1 Iu) H T Al ltac:(lia)
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_introl eq_refl))) Dom Byte _).
+ intros b len [B|[-> ->]];[now left|right;lia].
+ intros a End;change(memory t a=(if w2n a <? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(registered_interval_by_mode false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia) L F0 Ix Names Dom Byte Mem)).
Qed.
End Qz2d7f.
